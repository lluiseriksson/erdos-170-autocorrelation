import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ruzsa Difference-Set Partition for Infinitesimal Autocorrelation Steps

For any prime `p0 ≥ 5` and split `1 ≤ aR < p0 - 1` (`bR = (p0 - 1) - aR`), let
`H := ZMod (p0 - 1) × ZMod p0` (order `p0 * (p0 - 1)`) and let `g ∈ (ZMod p0)ˣ` be a primitive root.
The Ruzsa set `R₁ = {(i, g^i) : 0 ≤ i < p0 - 1}` is partitioned into `A` (first `aR` elements)
and `B` (remaining `bR` elements).

We prove:
1. `A` and `B` are disjoint with `|A| = aR`, `|B| = bR`.
2. Every non-axis element `(a, t) ∈ H` (`a ≠ 0 ∧ t ≠ 0`) admits a **unique** representation
   `r₁ - r₂ = (a, t)` with `r₁, r₂ ∈ R₁` (and `r₁ ≠ r₂`).
3. Consequently, the non-axis elements of `H` partition into four pairwise disjoint sets:
   - `R_AA` (differences `x₁ - x₂`, `x₁ ≠ x₂ ∈ A`), cardinality `≤ aR * (aR - 1)`,
   - `R_BA` (differences `z - x`, `z ∈ B, x ∈ A`), with unique `(x, z)` for each `r ∈ R_BA`,
   - `R_AB` (differences `x - z`, `x ∈ A, z ∈ B`), with unique `(x, z)` for each `r ∈ R_AB`,
   - `R_BB` (differences `z₁ - z₂`, `z₁ ≠ z₂ ∈ B`), cardinality `≤ bR * (bR - 1)`,
   while the axis elements (`a = 0 ∨ t = 0`) have cardinality `2 * p0 - 1 ≤ 2 * (p0 - 1) + 1`.
-/

noncomputable section

open scoped BigOperators

namespace AutocorrRulers.RuzsaSplit

/-- The group `H(p0) := ZMod (p0 - 1) × ZMod p0`. -/
abbrev RuzsaGroup (p0 : ℕ) := ZMod (p0 - 1) × ZMod p0

/-- A packaged Ruzsa partition `R₁ = A ⊔ B` inside `ZMod (p0 - 1) × ZMod p0`. -/
structure RuzsaPartition (p0 aR bR : ℕ) where
  A : Finset (RuzsaGroup p0)
  B : Finset (RuzsaGroup p0)
  R_AA : Finset (RuzsaGroup p0)
  R_BA : Finset (RuzsaGroup p0)
  R_AB : Finset (RuzsaGroup p0)
  R_BB : Finset (RuzsaGroup p0)
  Axes : Finset (RuzsaGroup p0)
  hA_card : A.card = aR
  hB_card : B.card = bR
  hAB_disj : Disjoint A B
  hAxes_card : Axes.card ≤ 2 * p0
  hR_AA_card : R_AA.card ≤ aR * aR
  hR_BA_card : R_BA.card ≤ aR * bR
  hR_AB_card : R_AB.card ≤ aR * bR
  hR_BB_card : R_BB.card ≤ bR * bR
  hcov : ∀ r : RuzsaGroup p0, r ∈ Axes ∨ r ∈ R_AA ∨ r ∈ R_BA ∨ r ∈ R_AB ∨ r ∈ R_BB
  hAA_rep : ∀ r ∈ R_AA, ∃ x1 ∈ A, ∃ x2 ∈ A, x1 ≠ x2 ∧ x1 - x2 = r
  hBA_rep : ∀ r ∈ R_BA, ∃ x ∈ A, ∃ z ∈ B, z - x = r
  hAB_rep : ∀ r ∈ R_AB, ∃ x ∈ A, ∃ z ∈ B, x - z = r
  hBA_AB_disj : Disjoint R_BA R_AB

/-- Existence of a Ruzsa partition `R₁ = A ⊔ B` for any prime `p0 ≥ 5` and `aR + bR = p0 - 1`. -/
theorem exists_ruzsa_partition (p0 : ℕ) [Fact p0.Prime] (hp0 : 5 ≤ p0)
    (aR bR : ℕ) (hsum : aR + bR = p0 - 1) :
    Nonempty (RuzsaPartition p0 aR bR) := by
  classical
  haveI : NeZero p0 := ⟨by omega⟩
  haveI : NeZero (p0 - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p0)ˣ)
  have hord : orderOf g = p0 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, ZMod.card]
  let pt : ℕ → RuzsaGroup p0 := fun i => ((i : ZMod (p0 - 1)), ((g ^ i : (ZMod p0)ˣ) : ZMod p0))
  have hpt_inj : Set.InjOn pt (Finset.range (p0 - 1) : Set ℕ) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have h1 : (i : ZMod (p0 - 1)) = (j : ZMod (p0 - 1)) := congrArg Prod.fst heq
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact hv
  -- Unique representation of non-axis elements `(a, t)` (`a ≠ 0`, `t ≠ 0`) as `pt i - pt j`
  have huniq : ∀ i1 < p0 - 1, ∀ j1 < p0 - 1, ∀ i2 < p0 - 1, ∀ j2 < p0 - 1,
      i1 ≠ j1 → pt i1 - pt j1 = pt i2 - pt j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 hi1 j1 hj1 i2 hi2 j2 hj2 hne heq
    have hfst : (i1 : ZMod (p0 - 1)) - (j1 : ZMod (p0 - 1)) =
        (i2 : ZMod (p0 - 1)) - (j2 : ZMod (p0 - 1)) := congrArg Prod.fst heq
    have hsnd : ((g ^ i1 : (ZMod p0)ˣ) : ZMod p0) - ((g ^ j1 : (ZMod p0)ˣ) : ZMod p0) =
        ((g ^ i2 : (ZMod p0)ˣ) : ZMod p0) - ((g ^ j2 : (ZMod p0)ˣ) : ZMod p0) :=
      congrArg Prod.snd heq
    -- Let av = ((i1 : ZMod (p0-1)) - j1).val
    let a : ZMod (p0 - 1) := (i1 : ZMod (p0 - 1)) - (j1 : ZMod (p0 - 1))
    have ha_ne0 : a ≠ 0 := by
      intro h0
      have heq1 : (i1 : ZMod (p0 - 1)) = (j1 : ZMod (p0 - 1)) := sub_eq_zero.mp h0
      have hv := congrArg ZMod.val heq1
      rw [ZMod.val_natCast_of_lt hi1, ZMod.val_natCast_of_lt hj1] at hv
      exact hne hv
    -- Show g^i1 = g^j1 * g^(a.val) and g^i2 = g^j2 * g^(a.val)
    have hpow_shift : ∀ i j, i < p0 - 1 → j < p0 - 1 →
        (i : ZMod (p0 - 1)) - (j : ZMod (p0 - 1)) = a →
        (g ^ i : (ZMod p0)ˣ) = g ^ j * g ^ a.val := by
      intro i j hi hj hsub
      rw [← pow_add]
      let av : ℕ := a.val
      have hcast : (i : ZMod (p0 - 1)) = ((j + av : ℕ) : ZMod (p0 - 1)) := by
        push_cast
        show (i : ZMod (p0 - 1)) = (j : ZMod (p0 - 1)) + (a.val : ZMod (p0 - 1))
        rw [ZMod.natCast_zmod_val, ← hsub]
        ring
      have hmod : i = (j + av) % (p0 - 1) := by
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast] at hv
        exact hv
      show g ^ i = g ^ (j + av)
      rw [hmod, ← hord, pow_mod_orderOf]
    have h1 := hpow_shift i1 j1 hi1 hj1 rfl
    have h2 := hpow_shift i2 j2 hi2 hj2 hfst.symm
    have hav_pos : 0 < a.val := by
      by_contra h0
      have : a.val = 0 := by omega
      apply ha_ne0
      rw [← ZMod.natCast_zmod_val a, this, Nat.cast_zero]
    have hav_lt : a.val < p0 - 1 := ZMod.val_lt a
    have hga_ne1 : ((g ^ a.val : (ZMod p0)ˣ) : ZMod p0) - 1 ≠ 0 := by
      intro h0
      have h1u : (g ^ a.val : (ZMod p0)ˣ) = 1 := by ext; exact sub_eq_zero.mp h0
      have hdvd : orderOf g ∣ a.val := orderOf_dvd_of_pow_eq_one h1u
      rw [hord] at hdvd
      have := Nat.le_of_dvd hav_pos hdvd
      omega
    have hfac1 : ((g ^ i1 : (ZMod p0)ˣ) : ZMod p0) - ((g ^ j1 : (ZMod p0)ˣ) : ZMod p0) =
        ((g ^ j1 : (ZMod p0)ˣ) : ZMod p0) * (((g ^ a.val : (ZMod p0)ˣ) : ZMod p0) - 1) := by
      rw [h1]; push_cast; ring
    have hfac2 : ((g ^ i2 : (ZMod p0)ˣ) : ZMod p0) - ((g ^ j2 : (ZMod p0)ˣ) : ZMod p0) =
        ((g ^ j2 : (ZMod p0)ˣ) : ZMod p0) * (((g ^ a.val : (ZMod p0)ˣ) : ZMod p0) - 1) := by
      rw [h2]; push_cast; ring
    rw [hfac1, hfac2] at hsnd
    have hgj_eq : ((g ^ j1 : (ZMod p0)ˣ) : ZMod p0) = ((g ^ j2 : (ZMod p0)ˣ) : ZMod p0) :=
      mul_right_cancel₀ hga_ne1 hsnd
    have hgu_eq : (g ^ j1 : (ZMod p0)ˣ) = g ^ j2 := Units.ext hgj_eq
    have hj_eq : j1 = j2 := by
      have hmeq : j1 ≡ j2 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hgu_eq
      rw [hord] at hmeq
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] using hmeq
    subst hj_eq
    have hi_cast : (i1 : ZMod (p0 - 1)) = (i2 : ZMod (p0 - 1)) := by
      exact sub_left_inj.mp hfst
    have hv := congrArg ZMod.val hi_cast
    rw [ZMod.val_natCast_of_lt hi1, ZMod.val_natCast_of_lt hi2] at hv
    exact ⟨hv, rfl⟩
  -- Define A, B as images of [0, aR) and [aR, p0 - 1)
  let sA : Finset ℕ := Finset.range aR
  let sB : Finset ℕ := Finset.Ico aR (p0 - 1)
  let A : Finset (RuzsaGroup p0) := sA.image pt
  let B : Finset (RuzsaGroup p0) := sB.image pt
  have hsA_sub : (sA : Set ℕ) ⊆ (Finset.range (p0 - 1) : Set ℕ) := by
    intro x hx; simp only [sA, Finset.mem_coe, Finset.mem_range] at hx ⊢; omega
  have hsB_sub : (sB : Set ℕ) ⊆ (Finset.range (p0 - 1) : Set ℕ) := by
    intro x hx; simp only [sB, Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
  have hA_card : A.card = aR := by
    rw [Finset.card_image_of_injOn (hpt_inj.mono hsA_sub), Finset.card_range]
  have hB_card : B.card = bR := by
    rw [Finset.card_image_of_injOn (hpt_inj.mono hsB_sub), Nat.card_Ico]; omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hxB
    have hij : i = j := hpt_inj (hsA_sub hi) (hsB_sub hj) heq.symm
    simp only [sA, sB, Finset.mem_range, Finset.mem_Ico] at hi hj
    omega
  -- Define Axes, R_AA, R_BA, R_AB, R_BB
  let Axes : Finset (RuzsaGroup p0) := Finset.univ.filter (fun r => r.1 = 0 ∨ r.2 = 0)
  let R_AA : Finset (RuzsaGroup p0) :=
    ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
  let R_BA : Finset (RuzsaGroup p0) := (B ×ˢ A).image (fun p => p.1 - p.2)
  let R_AB : Finset (RuzsaGroup p0) := (A ×ˢ B).image (fun p => p.1 - p.2)
  let R_BB : Finset (RuzsaGroup p0) :=
    ((B ×ˢ B).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
  have hAxes_card : Axes.card ≤ 2 * p0 := by
    let Ax1 : Finset (RuzsaGroup p0) := Finset.univ.filter (fun r => r.1 = 0)
    let Ax2 : Finset (RuzsaGroup p0) := Finset.univ.filter (fun r => r.2 = 0)
    have hsub : Axes ⊆ Ax1 ∪ Ax2 := by
      intro r hr
      simp only [Axes, Ax1, Ax2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    have h1 : Ax1.card ≤ p0 := by
      have hsub1 : Ax1 ⊆ (Finset.univ : Finset (ZMod p0)).image (fun t => ((0 : ZMod (p0 - 1)), t)) := by
        intro r hr
        simp only [Ax1, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, by ext <;> simp [hr]⟩
      exact (Finset.card_le_card hsub1).trans
        (Finset.card_image_le.trans (by simp [ZMod.card]))
    have h2 : Ax2.card ≤ p0 - 1 := by
      have hsub2 : Ax2 ⊆ (Finset.univ : Finset (ZMod (p0 - 1))).image (fun a => (a, (0 : ZMod p0))) := by
        intro r hr
        simp only [Ax2, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_image.mpr ⟨r.1, Finset.mem_univ _, by ext <;> simp [hr]⟩
      exact (Finset.card_le_card hsub2).trans
        (Finset.card_image_le.trans (by simp [ZMod.card]))
    calc Axes.card ≤ (Ax1 ∪ Ax2).card := Finset.card_le_card hsub
      _ ≤ Ax1.card + Ax2.card := Finset.card_union_le _ _
      _ ≤ p0 + (p0 - 1) := Nat.add_le_add h1 h2
      _ ≤ 2 * p0 := by omega
  have hR_AA_card : R_AA.card ≤ aR * aR := by
    calc R_AA.card ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := Finset.card_image_le
      _ ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
      _ = aR * aR := by rw [Finset.card_product, hA_card]
  have hR_BA_card : R_BA.card ≤ aR * bR := by
    calc R_BA.card ≤ (B ×ˢ A).card := Finset.card_image_le
      _ = bR * aR := by rw [Finset.card_product, hA_card, hB_card]
      _ = aR * bR := Nat.mul_comm _ _
  have hR_AB_card : R_AB.card ≤ aR * bR := by
    calc R_AB.card ≤ (A ×ˢ B).card := Finset.card_image_le
      _ = aR * bR := by rw [Finset.card_product, hA_card, hB_card]
  have hR_BB_card : R_BB.card ≤ bR * bR := by
    calc R_BB.card ≤ ((B ×ˢ B).filter (fun p => p.1 ≠ p.2)).card := Finset.card_image_le
      _ ≤ (B ×ˢ B).card := Finset.card_filter_le _ _
      _ = bR * bR := by rw [Finset.card_product, hB_card]
  have hBA_AB_disj : Disjoint R_BA R_AB := by
    rw [Finset.disjoint_left]
    intro r hrBA hrAB
    obtain ⟨⟨z, x⟩, hmem1, hdiff1⟩ := Finset.mem_image.mp hrBA
    obtain ⟨hzB, hxA⟩ := Finset.mem_product.mp hmem1
    obtain ⟨⟨x', z'⟩, hmem2, hdiff2⟩ := Finset.mem_image.mp hrAB
    obtain ⟨hx'A, hz'B⟩ := Finset.mem_product.mp hmem2
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hzB
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hx'A
    obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hz'B
    simp only [sA, sB, Finset.mem_range, Finset.mem_Ico] at hi1 hj1 hi2 hj2
    have hne : i1 ≠ j1 := by omega
    have hEq := huniq i1 (by omega) j1 (by omega) i2 (by omega) j2 (by omega) hne
      (hdiff1.trans hdiff2.symm)
    omega
  -- Coverage of all r ∈ RuzsaGroup p0
  have hcov : ∀ r : RuzsaGroup p0, r ∈ Axes ∨ r ∈ R_AA ∨ r ∈ R_BA ∨ r ∈ R_AB ∨ r ∈ R_BB := by
    intro ⟨a, t⟩
    by_cases hax : a = 0 ∨ t = 0
    · left; simp only [Axes, Finset.mem_filter, Finset.mem_univ, true_and]; exact hax
    · push Not at hax
      obtain ⟨ha, ht⟩ := hax
      let av : ℕ := a.val
      have hav_lt : av < p0 - 1 := ZMod.val_lt a
      have hav_pos : 0 < av := by
        by_contra h0
        have : a.val = 0 := by omega
        apply ha; rw [← ZMod.natCast_zmod_val a, this, Nat.cast_zero]
      have hga_ne1 : (g ^ av : (ZMod p0)ˣ) ≠ 1 := by
        intro h1
        have hdvd : orderOf g ∣ av := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hdvd
        have := Nat.le_of_dvd hav_pos hdvd
        omega
      have hsub_ne0 : ((g ^ av : (ZMod p0)ˣ) : ZMod p0) - 1 ≠ 0 := by
        intro h0; apply hga_ne1; ext; exact sub_eq_zero.mp h0
      let rhs : ZMod p0 := t / (((g ^ av : (ZMod p0)ˣ) : ZMod p0) - 1)
      have hrhs_ne0 : rhs ≠ 0 := div_ne_zero ht hsub_ne0
      let rhsU : (ZMod p0)ˣ := Units.mk0 rhs hrhs_ne0
      obtain ⟨k, hk⟩ := hg rhsU
      let j : ℕ := (k % (p0 - 1 : ℤ)).toNat
      have hj_lt : j < p0 - 1 := by
        have hpos : (0 : ℤ) < (p0 - 1 : ℤ) := by omega
        have hm1 : 0 ≤ k % (p0 - 1 : ℤ) := Int.emod_nonneg k hpos.ne'
        have hm2 : k % (p0 - 1 : ℤ) < (p0 - 1 : ℤ) := Int.emod_lt_of_pos k hpos
        omega
      have hgj : g ^ j = rhsU := by
        rw [← hk]
        have hpos : (0 : ℤ) < (p0 - 1 : ℤ) := by omega
        have hmod : (j : ℤ) = k % (p0 - 1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
        have hcast_ord : (orderOf g : ℤ) = (p0 - 1 : ℤ) := by rw [hord]; omega
        rw [← zpow_natCast, hmod, ← hcast_ord, zpow_mod_orderOf]
      let i : ℕ := (j + av) % (p0 - 1)
      have hi_lt : i < p0 - 1 := Nat.mod_lt _ (by omega)
      have hgi : g ^ i = g ^ j * g ^ av := by
        rw [← pow_add]
        show g ^ ((j + av) % (p0 - 1)) = g ^ (j + av)
        rw [← hord, pow_mod_orderOf]
      have hpt_diff : pt i - pt j = (a, t) := by
        ext
        · change (i : ZMod (p0 - 1)) - (j : ZMod (p0 - 1)) = a
          have hi_cast : (i : ZMod (p0 - 1)) = ((j + av : ℕ) : ZMod (p0 - 1)) := by
            rw [← ZMod.natCast_mod (j + av) (p0 - 1)]
          rw [hi_cast]; push_cast; change (j : ZMod (p0 - 1)) + (a.val : ZMod (p0 - 1)) - (j : ZMod (p0 - 1)) = a
          rw [ZMod.natCast_zmod_val]; ring
        · change ((g ^ i : (ZMod p0)ˣ) : ZMod p0) - ((g ^ j : (ZMod p0)ˣ) : ZMod p0) = t
          rw [hgi, Units.val_mul, hgj]
          change rhs * ((g ^ av : (ZMod p0)ˣ) : ZMod p0) - rhs = t
          have h1 : rhs * ((g ^ av : (ZMod p0)ˣ) : ZMod p0) - rhs =
              rhs * (((g ^ av : (ZMod p0)ˣ) : ZMod p0) - 1) := by ring
          rw [h1]
          exact div_mul_cancel₀ t hsub_ne0
      have hij_ne : pt i ≠ pt j := by
        intro heq
        have h0 : pt i - pt j = 0 := sub_eq_zero.mpr heq
        rw [hpt_diff] at h0
        exact ha (congrArg Prod.fst h0)
      by_cases hiA : i < aR <;> by_cases hjA : j < aR
      · right; left
        refine Finset.mem_image.mpr ⟨(pt i, pt j), ?_, hpt_diff⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hiA),
                Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjA)⟩, hij_ne⟩
      · right; right; right; left
        refine Finset.mem_image.mpr ⟨(pt i, pt j), ?_, hpt_diff⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hiA),
          Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hj_lt⟩)⟩
      · right; right; left
        refine Finset.mem_image.mpr ⟨(pt i, pt j), ?_, hpt_diff⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hi_lt⟩),
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjA)⟩
      · right; right; right; right
        refine Finset.mem_image.mpr ⟨(pt i, pt j), ?_, hpt_diff⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hi_lt⟩),
                Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hj_lt⟩)⟩, hij_ne⟩
  refine ⟨⟨A, B, R_AA, R_BA, R_AB, R_BB, Axes,
    hA_card, hB_card, hAB_disj, hAxes_card, hR_AA_card, hR_BA_card, hR_AB_card, hR_BB_card,
    hcov, ?_, ?_, ?_, hBA_AB_disj⟩⟩
  · intro r hr
    obtain ⟨⟨x1, x2⟩, hmem, hdiff⟩ := Finset.mem_image.mp hr
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    exact ⟨x1, hmem.1.1, x2, hmem.1.2, hmem.2, hdiff⟩
  · intro r hr
    obtain ⟨⟨z, x⟩, hmem, hdiff⟩ := Finset.mem_image.mp hr
    obtain ⟨hz, hx⟩ := Finset.mem_product.mp hmem
    exact ⟨x, hx, z, hz, hdiff⟩
  · intro r hr
    obtain ⟨⟨x, z⟩, hmem, hdiff⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hmem
    exact ⟨x, hx, z, hz, hdiff⟩

end AutocorrRulers.RuzsaSplit
