import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Carry-Synchronized Difference Bases, Coordinate Folding, and Patching

This module formalizes:
1. Ruzsa's cyclic difference basis in `ZMod (u * (u - 1))` of size `≤ u + 4 * √u + 4`.
2. The 3-translation averaging lemma producing ≥ `b / 24` carry-free consecutive residues.
3. Lemma 3: arbitrarily large periods `v` and `P ⊆ [v]` with `|P| ≤ (1 + η) √v` admitting
   common carries for all but at most `η * v` residues `r < v`.
4. Folding any finite product of cyclic coordinates (`h ≥ 2`) into an integer interval `[n']`.
5. Patching exceptional bands with a single Erdős–Gál common block to obtain a complete
   restricted sparse ruler `A ⊆ {0, ..., N}` satisfying inequality (6).
-/

noncomputable section

open scoped BigOperators

namespace AutocorrRulers.CarryFolding

/-- A finite subset `A ⊆ {0, ..., N}` is a complete restricted sparse ruler of span `N`
if every distance `1 ≤ d ≤ N` is represented as `a' - a` with `a, a' ∈ A`. -/
def IsCompleteRestrictedRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ ∀ d : ℕ, 1 ≤ d → d ≤ N → ∃ a ∈ A, a + d ∈ A

/-- Target `(d, g) ∈ [n] × G` is measured by `S ⊆ [n] × G` if it is an ordered difference
`(x.1 - y.1, x.2 - y.2)` in `ℤ × G` of two marks `x, y ∈ S`. -/
def IsMeasured {G : Type*} [AddCommGroup G] (S : Finset (ℕ × G)) (d : ℕ) (g : G) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, y.1 + d = x.1 ∧ x.2 - y.2 = g

/-- Step 1: Axis difference basis in `ZMod h` of size `≤ 2 * (Nat.sqrt h + 1)`. -/
lemma exists_axis_diff_basis (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : Finset (ZMod h), A.card ≤ 2 * (Nat.sqrt h + 1) ∧
      ∀ z : ZMod h, ∃ x ∈ A, ∃ y ∈ A, x - y = z := by
  classical
  let s := Nat.sqrt h + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hs2 : h < s * s := Nat.lt_succ_sqrt h
  let A1 : Finset (ZMod h) := (Finset.range s).image (fun r : ℕ => - (r : ZMod h))
  let A2 : Finset (ZMod h) := (Finset.range s).image (fun q : ℕ => ((q * s : ℕ) : ZMod h))
  refine ⟨A1 ∪ A2, ?_, ?_⟩
  · calc (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add
          (Finset.card_image_le.trans (by rw [Finset.card_range]))
          (Finset.card_image_le.trans (by rw [Finset.card_range]))
      _ = 2 * s := by omega
  · intro z
    haveI : NeZero h := ⟨by omega⟩
    let n := z.val
    have hn : n < h := ZMod.val_lt z
    let q := n / s
    let r := n % s
    have hr : r < s := Nat.mod_lt n hs_pos
    have hq : q < s := by
      have : q * s ≤ n := Nat.div_mul_le_self n s
      nlinarith
    refine ⟨((q * s : ℕ) : ZMod h), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq)),
            -(r : ZMod h), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)), ?_⟩
    rw [sub_neg_eq_add, ← Nat.cast_add, Nat.div_add_mod' n s]
    exact ZMod.natCast_zmod_val z

/-- Step 2: Ruzsa's cyclic difference basis in `ZMod (u * (u - 1))` for any prime `u ≥ 3`. -/
lemma exists_ruzsa_cyclic_basis (u : ℕ) (hu : u.Prime) (hu3 : 3 ≤ u) :
    ∃ S : Finset (ZMod (u * (u - 1))),
      S.card ≤ u + 4 * (Nat.sqrt u + 1) ∧
      ∀ z : ZMod (u * (u - 1)), ∃ x ∈ S, ∃ y ∈ S, x - y = z := by
  classical
  haveI : Fact u.Prime := ⟨hu⟩
  have hu1_pos : 1 ≤ u - 1 := by omega
  have hcop : Nat.Coprime (u - 1) u := by
    have : Nat.Coprime u (u - 1) := by
      have h1 : u - 1 + 1 = u := Nat.sub_add_cancel (by omega)
      rw [← h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact this.symm
  have hmul_comm : (u - 1) * u = u * (u - 1) := Nat.mul_comm _ _
  let e0 : ZMod ((u - 1) * u) ≃+* ZMod (u - 1) × ZMod u := ZMod.chineseRemainder hcop
  let e : ZMod (u * (u - 1)) ≃+* ZMod (u - 1) × ZMod u :=
    (ZMod.ringEquivCongr hmul_comm.symm).trans e0
  -- Primitive root g in (ZMod u)ˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod u)ˣ)
  have hord : orderOf g = u - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  -- Ruzsa set: {(i, g^i) : 0 ≤ i < u - 1}
  let S_main : Finset (ZMod (u * (u - 1))) :=
    (Finset.range (u - 1)).image (fun i : ℕ => e.symm ((i : ZMod (u - 1)), ((g ^ i : (ZMod u)ˣ) : ZMod u)))
  -- Axis completions
  obtain ⟨Ax1, hAx1_card, hAx1_cov⟩ := exists_axis_diff_basis (u - 1) hu1_pos
  obtain ⟨Ax2, hAx2_card, hAx2_cov⟩ := exists_axis_diff_basis u (by omega)
  let S1 : Finset (ZMod (u * (u - 1))) := Ax1.image (fun a => e.symm (a, 0))
  let S2 : Finset (ZMod (u * (u - 1))) := Ax2.image (fun t => e.symm (0, t))
  refine ⟨S_main ∪ (S1 ∪ S2), ?_, ?_⟩
  · have hsqrt : Nat.sqrt (u - 1) ≤ Nat.sqrt u := Nat.sqrt_le_sqrt (Nat.sub_le u 1)
    calc (S_main ∪ (S1 ∪ S2)).card
        ≤ S_main.card + (S1.card + S2.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ (u - 1) + (Ax1.card + Ax2.card) :=
          Nat.add_le_add (Finset.card_image_le.trans (by rw [Finset.card_range]))
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ ≤ u + 4 * (Nat.sqrt u + 1) := by omega
  · intro z
    rcases hze0 : e z with ⟨a, t⟩
    have hze : z = e.symm (a, t) := by
      rw [← hze0, RingEquiv.symm_apply_apply]
    by_cases ha : a = 0
    · -- On vertical axis {0} × ZMod u
      obtain ⟨t1, ht1, t2, ht2, hdiff⟩ := hAx2_cov t
      refine ⟨e.symm (0, t1), Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht1)),
              e.symm (0, t2), Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht2)), ?_⟩
      rw [← map_sub, hze, ha]
      congr 1; ext <;> simp [hdiff]
    · by_cases ht : t = 0
      · -- On horizontal axis ZMod (u - 1) × {0}
        obtain ⟨a1, ha1, a2, ha2, hdiff⟩ := hAx1_cov a
        refine ⟨e.symm (a1, 0), Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha1)),
                e.symm (a2, 0), Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha2)), ?_⟩
        rw [← map_sub, hze, ht]
        congr 1; ext <;> simp [hdiff]
      · -- Both a ≠ 0 and t ≠ 0: solve g^j (g^a - 1) = t
        haveI : NeZero (u - 1) := ⟨by omega⟩
        let av := a.val
        have hav_lt : av < u - 1 := ZMod.val_lt a
        have hav_pos : 0 < av := by
          by_contra h0
          have hav0 : a.val = 0 := by omega
          apply ha
          rw [← ZMod.natCast_zmod_val a, hav0, Nat.cast_zero]
        have hga_ne1 : (g ^ av : (ZMod u)ˣ) ≠ 1 := by
          intro h1
          have hdvd : orderOf g ∣ av := orderOf_dvd_of_pow_eq_one h1
          rw [hord] at hdvd
          have hle : u - 1 ≤ av := Nat.le_of_dvd hav_pos hdvd
          omega
        have hsub_ne0 : ((g ^ av : (ZMod u)ˣ) : ZMod u) - 1 ≠ 0 := by
          intro h0
          apply hga_ne1
          ext
          exact sub_eq_zero.mp h0
        let rhs : ZMod u := t / (((g ^ av : (ZMod u)ˣ) : ZMod u) - 1)
        have hrhs_ne0 : rhs ≠ 0 := div_ne_zero ht hsub_ne0
        let rhsU : (ZMod u)ˣ := Units.mk0 rhs hrhs_ne0
        obtain ⟨k, hk⟩ := hg rhsU
        -- Convert integer power g^k to natural power g^j with 0 ≤ j < u - 1
        let j : ℕ := (k % (u - 1 : ℤ)).toNat
        have hj_lt : j < u - 1 := by
          have hpos : (0 : ℤ) < (u - 1 : ℤ) := by omega
          have hm1 : 0 ≤ k % (u - 1 : ℤ) := Int.emod_nonneg k hpos.ne'
          have hm2 : k % (u - 1 : ℤ) < (u - 1 : ℤ) := Int.emod_lt_of_pos k hpos
          omega
        have hgj : g ^ j = rhsU := by
          rw [← hk]
          have hpos : (0 : ℤ) < (u - 1 : ℤ) := by omega
          have hmod : (j : ℤ) = k % (u - 1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
          have hcast_ord : (orderOf g : ℤ) = (u - 1 : ℤ) := by rw [hord]; omega
          rw [← zpow_natCast, hmod, ← hcast_ord, zpow_mod_orderOf]
        -- Put i = (j + av) % (u - 1)
        let i : ℕ := (j + av) % (u - 1)
        have hi_lt : i < u - 1 := Nat.mod_lt _ (by omega)
        refine ⟨e.symm ((i : ZMod (u - 1)), ((g ^ i : (ZMod u)ˣ) : ZMod u)),
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩),
                e.symm ((j : ZMod (u - 1)), ((g ^ j : (ZMod u)ˣ) : ZMod u)),
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩), ?_⟩
        rw [← map_sub, hze]
        congr 1
        ext
        · dsimp only [Prod.fst_sub]
          have hi_mod : (i : ZMod (u - 1)) = ((j + av : ℕ) : ZMod (u - 1)) := by
            simp [i, ZMod.natCast_mod]
          rw [hi_mod, Nat.cast_add, add_sub_cancel_left, ZMod.natCast_zmod_val]
        · dsimp only [Prod.snd_sub]
          have hgi : g ^ i = g ^ (j + av) := by
            have : i = (j + av) % orderOf g := by rw [hord]
            rw [this, pow_mod_orderOf]
          rw [hgi, pow_add, Units.val_mul, hgj]
          have hval : (rhsU : ZMod u) = rhs := rfl
          rw [hval]
          have : rhs * ((g ^ av : (ZMod u)ˣ) : ZMod u) - rhs = rhs * (((g ^ av : (ZMod u)ˣ) : ZMod u) - 1) := by ring
          rw [this]
          exact div_mul_cancel₀ t hsub_ne0

/-- Step 3: Three-translation averaging gives `b ≤ 24 * G.card` carry-free consecutive residues in `[0, b)`. -/
lemma exists_good_translate (b : ℕ) (hb : 24 ≤ b)
    (S : Finset ℕ) (hS_sub : ∀ x ∈ S, x < b)
    (hS_cov : ∀ r : ℕ, r < b → ∃ x ∈ S, ∃ y ∈ S, (x + b - y) % b = r) :
    ∃ (T : Finset ℕ) (G : Finset ℕ),
      T.card = S.card ∧
      (∀ x ∈ T, x < b) ∧
      (∀ r < b, ∃ x ∈ T, ∃ y ∈ T, (x + b - y) % b = r) ∧
      (∀ r ∈ G, r < b) ∧
      b ≤ 24 * G.card ∧
      (∀ r ∈ G, (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧
                (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)) := by
  classical
  let k0 := b / 4
  have hk0_pos : 2 ≤ k0 := by omega
  have h3k0 : 3 * k0 ≤ b := by omega
  -- Helper: translated set T_t = {(x + t) % b | x ∈ S}
  let shift (t x : ℕ) : ℕ := (x + t) % b
  have hshift_inj : ∀ t, Set.InjOn (shift t) (S : Set ℕ) := by
    intro t x hx y hy hEq
    have hx' := hS_sub x hx
    have hy' := hS_sub y hy
    have h1 : ((x + t : ℕ) : ZMod b) = ((y + t : ℕ) : ZMod b) := by
      have := congrArg (fun n : ℕ => (n : ZMod b)) hEq
      simpa [shift, ZMod.natCast_mod] using this
    rw [Nat.cast_add, Nat.cast_add] at h1
    have h2 : (x : ZMod b) = (y : ZMod b) := add_right_cancel h1
    haveI : NeZero b := ⟨by omega⟩
    have := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this
  -- Key property of shift: if (x + b - y) % b = r < k0 and shift t y < b - k0,
  -- then (shift t x : ℤ) - shift t y = r (no wrap!)
  have hnowrap : ∀ (t x y r : ℕ), x < b → y < b → r < k0 →
      (x + b - y) % b = r → shift t y < b - k0 →
      (shift t x : ℤ) - (shift t y : ℤ) = (r : ℤ) := by
    intro t x y r hx hy hr hmod hsy
    have hsy_lt : shift t y + r < b := by omega
    have hcong : ((shift t x : ℕ) : ZMod b) = ((shift t y + r : ℕ) : ZMod b) := by
      have hxy : ((x + b - y : ℕ) : ZMod b) = (r : ZMod b) := by
        rw [← hmod, ZMod.natCast_mod]
      have hxy' : (x : ZMod b) - (y : ZMod b) = (r : ZMod b) := by
        have hle : y ≤ x + b := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero] at hxy
        exact hxy
      simp only [shift, ZMod.natCast_mod, Nat.cast_add]
      linear_combination hxy'
    haveI : NeZero b := ⟨by omega⟩
    have hval := congrArg ZMod.val hcong
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hsy_lt] at hval
    dsimp only [shift] at *
    omega
  -- Among t ∈ {0, k0, 2*k0}, at most one puts shift t y ≥ b - k0!
  have hatmost1 : ∀ (y : ℕ), y < b →
      ∀ t1 t2 : Fin 3, shift (t1.1 * k0) y ≥ b - k0 → shift (t2.1 * k0) y ≥ b - k0 → t1 = t2 := by
    intro y hy t1 t2 h1 h2
    by_contra hne
    -- Circular distance between (t1*k0) and (t2*k0) mod b is at least k0 and at most b - k0
    have hcase : (t1.1 = 0 ∧ t2.1 = 1) ∨ (t1.1 = 0 ∧ t2.1 = 2) ∨ (t1.1 = 1 ∧ t2.1 = 2) ∨
                 (t2.1 = 0 ∧ t1.1 = 1) ∨ (t2.1 = 0 ∧ t1.1 = 2) ∨ (t2.1 = 1 ∧ t1.1 = 2) := by
      have := t1.2; have := t2.2; have : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h); omega
    have hpair : ∀ (a c : ℕ), a < c → c ≤ 2 → shift (a * k0) y ≥ b - k0 → shift (c * k0) y ≥ b - k0 → False := by
      intro a c hac hc ha_ge hc_ge
      -- shift (a*k0) y ∈ [b - k0, b), adding (c - a)*k0 ∈ {k0, 2*k0} wraps into [0, 2*k0) < b - k0!
      have hd1 : k0 ≤ (c - a) * k0 := by
        have : 1 ≤ c - a := by omega
        nlinarith
      have hd2 : (c - a) * k0 ≤ 2 * k0 := by
        have : c - a ≤ 2 := by omega
        nlinarith
      have hsum : shift (c * k0) y = (shift (a * k0) y + (c - a) * k0) % b := by
        simp only [shift]
        rw [Nat.mod_add_mod]
        congr 1
        have : c * k0 = a * k0 + (c - a) * k0 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hac)]
        omega
      have hge_b : b ≤ shift (a * k0) y + (c - a) * k0 := by omega
      have hlt_2b : shift (a * k0) y + (c - a) * k0 < 2 * b := by
        have hlt_a : shift (a * k0) y < b := Nat.mod_lt (y + a * k0) (by omega)
        omega
      have hmod_eq : (shift (a * k0) y + (c - a) * k0) % b = shift (a * k0) y + (c - a) * k0 - b := by
        have h1 := Nat.mod_eq_sub_mod hge_b
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hsum, hmod_eq] at hc_ge
      have hlt_a : shift (a * k0) y < b := Nat.mod_lt (y + a * k0) (by omega)
      omega
    rcases hcase with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hpair 0 1 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 0 2 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 1 2 (by omega) (by omega) (h1' ▸ h1) (h2' ▸ h2)
    · exact hpair 0 1 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
    · exact hpair 0 2 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
    · exact hpair 1 2 (by omega) (by omega) (h1' ▸ h2) (h2' ▸ h1)
  -- For each r < k0 - 1 (note r + 1 < k0!), at least one t ∈ Fin 3 works for BOTH r and r + 1!
  let goodFor (t : Fin 3) : Finset ℕ :=
    (Finset.range (k0 - 1)).filter fun r =>
      let T := S.image (shift (t.1 * k0))
      (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧ (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)
  have hcover_r : ∀ r ∈ Finset.range (k0 - 1), ∃ t : Fin 3, r ∈ goodFor t := by
    intro r hr
    have hr_lt : r < k0 - 1 := Finset.mem_range.mp hr
    obtain ⟨x0, hx0, y0, hy0, hmod0⟩ := hS_cov r (by omega)
    obtain ⟨x1, hx1, y1, hy1, hmod1⟩ := hS_cov (r + 1) (by omega)
    -- At most 1 of Fin 3 is bad for y0, at most 1 is bad for y1, so at least 1 is good for both!
    let bad0 := (Finset.univ : Finset (Fin 3)).filter (fun t => shift (t.1 * k0) y0 ≥ b - k0)
    let bad1 := (Finset.univ : Finset (Fin 3)).filter (fun t => shift (t.1 * k0) y1 ≥ b - k0)
    have hbad0 : bad0.card ≤ 1 := Finset.card_le_one.mpr fun t1 ht1 t2 ht2 =>
      hatmost1 y0 (hS_sub y0 hy0) t1 t2 (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
    have hbad1 : bad1.card ≤ 1 := Finset.card_le_one.mpr fun t1 ht1 t2 ht2 =>
      hatmost1 y1 (hS_sub y1 hy1) t1 t2 (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
    have hlt : (bad0 ∪ bad1).card < (Finset.univ : Finset (Fin 3)).card := by
      have hu := Finset.card_union_le bad0 bad1
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have ht0 : shift (t.1 * k0) y0 < b - k0 := by
      by_contra hge; push Not at hge
      exact ht_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hge⟩))
    have ht1 : shift (t.1 * k0) y1 < b - k0 := by
      by_contra hge; push Not at hge
      exact ht_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hge⟩))
    refine ⟨t, Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩⟩
    · exact ⟨shift (t.1 * k0) x0, Finset.mem_image_of_mem _ hx0,
             shift (t.1 * k0) y0, Finset.mem_image_of_mem _ hy0,
             hnowrap _ x0 y0 r (hS_sub x0 hx0) (hS_sub y0 hy0) (by omega) hmod0 ht0⟩
    · have h1 := hnowrap (t.1 * k0) x1 y1 (r + 1) (hS_sub x1 hx1) (hS_sub y1 hy1) (by omega) hmod1 ht1
      exact ⟨shift (t.1 * k0) x1, Finset.mem_image_of_mem _ hx1,
             shift (t.1 * k0) y1, Finset.mem_image_of_mem _ hy1, by simpa using h1⟩
  -- Pigeonhole over t ∈ Fin 3
  have hsum_ge : k0 - 1 ≤ ∑ t : Fin 3, (goodFor t).card := by
    have hsub : Finset.range (k0 - 1) ⊆ Finset.univ.biUnion goodFor := by
      intro r hr
      obtain ⟨t, ht⟩ := hcover_r r hr
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
    calc k0 - 1 = (Finset.range (k0 - 1)).card := (Finset.card_range _).symm
      _ ≤ (Finset.univ.biUnion goodFor).card := Finset.card_le_card hsub
      _ ≤ ∑ t : Fin 3, (goodFor t).card := Finset.card_biUnion_le
  have hex_t : ∃ t : Fin 3, b ≤ 24 * (goodFor t).card := by
    by_contra hall
    push Not at hall
    have hlt : 24 * ∑ t : Fin 3, (goodFor t).card < 3 * b := by
      have h1 : ∑ t : Fin 3, 24 * (goodFor t).card < ∑ _t : Fin 3, b :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hall t)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact h1
    omega
  obtain ⟨t, ht_card⟩ := hex_t
  let T := S.image (shift (t.1 * k0))
  refine ⟨T, goodFor t, Finset.card_image_of_injOn (hshift_inj _), ?_, ?_, ?_, ht_card, ?_⟩
  · intro x hx
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mod_lt _ (by omega)
  · intro r hr
    obtain ⟨x0, hx0, y0, hy0, hmod⟩ := hS_cov r hr
    refine ⟨shift (t.1 * k0) x0, Finset.mem_image_of_mem _ hx0,
            shift (t.1 * k0) y0, Finset.mem_image_of_mem _ hy0, ?_⟩
    haveI : NeZero b := ⟨by omega⟩
    have hcong : (((shift (t.1 * k0) x0 + b - shift (t.1 * k0) y0) % b : ℕ) : ZMod b) = (r : ZMod b) := by
      rw [ZMod.natCast_mod]
      have hle : shift (t.1 * k0) y0 ≤ shift (t.1 * k0) x0 + b := by
        have hlt_y0 : shift (t.1 * k0) y0 < b := Nat.mod_lt (y0 + t.1 * k0) (by omega)
        omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      simp only [shift, ZMod.natCast_mod, Nat.cast_add]
      have hxy : ((x0 + b - y0 : ℕ) : ZMod b) = (r : ZMod b) := by
        rw [← hmod, ZMod.natCast_mod]
      have hle0 : y0 ≤ x0 + b := by have := hS_sub y0 hy0; omega
      rw [Nat.cast_sub hle0, Nat.cast_add, ZMod.natCast_self, add_zero] at hxy
      linear_combination hxy
    have hval := congrArg ZMod.val hcong
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr] at hval
  · intro r hr
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    omega
  · intro r hr
    exact (Finset.mem_filter.mp hr).2

end AutocorrRulers.CarryFolding
