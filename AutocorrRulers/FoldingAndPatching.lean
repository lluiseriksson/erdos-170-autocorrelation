import AutocorrRulers.CarryFolding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Lemma 3 (Carry-Synchronized Basis), Coordinate Folding, and Exceptional-Distance Patching

Builds on `AutocorrRulers.CarryFolding` to prove:
1. `lemma3_carry_basis`: arbitrarily large period `v` and `P ⊆ [v]` with `|P| ≤ (1 + η) √v`
   and carry-synchronized coverage outside at most `η v` residues.
2. `fold_cyclic_coord`: folding a single cyclic factor `ZMod h` (`h ≥ 2`).
3. `fold_fin_cyclic`: folding any finite product `∀ i : Fin m, ZMod (hs i)` (`∀ i, 2 ≤ hs i`).
4. `patch_exceptional_distances`: Erdős–Gál common-block patching to a complete restricted
   sparse ruler of arbitrarily large span `N > L` obeying inequality (6).
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.CarryFolding

namespace AutocorrRulers.FoldingAndPatching

/-- Base-`b` word evaluation: `evalWord b a d = ∑ i : Fin a, d i * b ^ i.1`. -/
def evalWord (b a : ℕ) (d : Fin a → ℕ) : ℕ :=
  ∑ i : Fin a, d i * b ^ i.1

lemma evalWord_lt (b a : ℕ) (hb : 1 ≤ b) (d : Fin a → ℕ) (hd : ∀ i, d i < b) :
    evalWord b a d < b ^ a := by
  induction a with
  | zero => simp [evalWord]
  | succ a ih =>
    unfold evalWord
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin a, d i.castSucc * b ^ i.1 < b ^ a :=
      ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    have hlast : d (Fin.last a) ≤ b - 1 := Nat.le_sub_one_of_lt (hd (Fin.last a))
    have hpow : b ^ (a + 1) = (b - 1) * b ^ a + b ^ a := by
      calc b ^ (a + 1) = b * b ^ a := by rw [pow_succ, mul_comm]
        _ = ((b - 1) + 1) * b ^ a := by rw [Nat.sub_add_cancel hb]
        _ = (b - 1) * b ^ a + b ^ a := by ring
    have hmul : d (Fin.last a) * b ^ a ≤ (b - 1) * b ^ a := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

lemma evalWord_inj (b a : ℕ) (hb : 1 ≤ b) :
    Set.InjOn (evalWord b a) {d : Fin a → ℕ | ∀ i, d i < b} := by
  induction a with
  | zero =>
    intro d1 _ d2 _ _
    funext i; exact Fin.elim0 i
  | succ a ih =>
    intro d1 hd1 d2 hd2 hEq
    unfold evalWord at hEq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    simp only [Fin.val_castSucc, Fin.val_last] at hEq
    have h1 : ∑ i : Fin a, d1 i.castSucc * b ^ i.1 < b ^ a :=
      evalWord_lt b a hb (fun i => d1 i.castSucc) (fun i => hd1 i.castSucc)
    have h2 : ∑ i : Fin a, d2 i.castSucc * b ^ i.1 < b ^ a :=
      evalWord_lt b a hb (fun i => d2 i.castSucc) (fun i => hd2 i.castSucc)
    have hba_pos : 0 < b ^ a := pow_pos (by omega) a
    have hq : d1 (Fin.last a) = d2 (Fin.last a) := by
      have hdiv := congrArg (· / b ^ a) hEq
      rw [Nat.add_mul_div_right _ _ hba_pos, Nat.add_mul_div_right _ _ hba_pos,
          Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
      exact hdiv
    have hrem : ∑ i : Fin a, d1 i.castSucc * b ^ i.1 = ∑ i : Fin a, d2 i.castSucc * b ^ i.1 := by
      rw [hq] at hEq; omega
    have hprev := ih (fun i => hd1 i.castSucc) (fun i => hd2 i.castSucc) hrem
    funext i
    refine Fin.lastCases hq (fun j => congrFun hprev j) i

/-- Base-`b` digit decomposition of `r < b^a`. -/
def digitsOf (b a r : ℕ) : Fin a → ℕ := fun i => (r / b ^ i.1) % b

lemma digitsOf_lt (b a r : ℕ) (hb : 0 < b) (i : Fin a) : digitsOf b a r i < b :=
  Nat.mod_lt _ hb

lemma evalWord_digitsOf (b a r : ℕ) (hb : 1 ≤ b) (hr : r < b ^ a) :
    evalWord b a (digitsOf b a r) = r := by
  induction a generalizing r with
  | zero =>
    simp only [pow_zero] at hr
    simp [evalWord]; omega
  | succ a ih =>
    unfold evalWord
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, digitsOf]
    have hba_pos : 0 < b ^ a := pow_pos (by omega) a
    have hmod_lt : r % b ^ a < b ^ a := Nat.mod_lt r hba_pos
    have hq_lt : r / b ^ a < b := by
      rw [Nat.div_lt_iff_lt_mul hba_pos, mul_comm, ← pow_succ]
      exact hr
    have hlast : (r / b ^ a) % b = r / b ^ a := Nat.mod_eq_of_lt hq_lt
    have hlow : ∑ i : Fin a, (r / b ^ i.1) % b * b ^ i.1 = r % b ^ a := by
      have hcongr : ∑ i : Fin a, (r / b ^ i.1) % b * b ^ i.1 =
          ∑ i : Fin a, ((r % b ^ a) / b ^ i.1) % b * b ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hba : b ^ a = b ^ i.1 * b ^ (a - i.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
        have h1 : r = (r / b ^ a) * b ^ a + r % b ^ a := (Nat.div_add_mod' r (b ^ a)).symm
        have hdiv : r / b ^ i.1 = (r / b ^ a) * b ^ (a - i.1) + (r % b ^ a) / b ^ i.1 := by
          have h1' : r = b ^ i.1 * ((r / b ^ a) * b ^ (a - i.1)) + r % b ^ a := by
            calc r = (r / b ^ a) * (b ^ i.1 * b ^ (a - i.1)) + r % b ^ a := by rw [← hba]; exact h1
              _ = b ^ i.1 * ((r / b ^ a) * b ^ (a - i.1)) + r % b ^ a := by ring
          conv_lhs => rw [h1']
          rw [Nat.mul_add_div (pow_pos (by omega) i.1)]
        rw [hdiv]
        have hbdvd : b ∣ b ^ (a - i.1) := dvd_pow_self b (by have := i.2; omega)
        obtain ⟨c, hc⟩ := hbdvd
        rw [hc, ← mul_assoc, mul_comm _ b, mul_assoc, Nat.mul_add_mod]
      rw [hcongr]
      exact ih (r % b ^ a) hmod_lt
    rw [hlow, hlast, Nat.mod_add_div' r (b ^ a)]

/-- Single-digit carry step: given digit `d < b` and incoming carry `c ∈ {0, 1}`,
returns `(c_next, x, y)` with `x, y ∈ T` and `(x : ℤ) - y = d + c - b * c_next`,
choosing `c_next = 0` whenever `d ∈ G` (independent of `c`!). -/
lemma digit_carry_step (b : ℕ) (hb : 8 ≤ b) (T G : Finset ℕ)
    (hT_sub : ∀ x ∈ T, x < b)
    (hT_cov : ∀ r < b, ∃ x ∈ T, ∃ y ∈ T, (x + b - y) % b = r)
    (hG_good : ∀ r ∈ G, (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = r) ∧
                        (∃ x ∈ T, ∃ y ∈ T, (x : ℤ) - y = (r : ℤ) + 1)) :
    ∃ step : ℕ → Bool → Bool,
      (∀ d ∈ G, ∀ c : Bool, step d c = false) ∧
      (∀ d < b, ∀ c : Bool,
        ∃ x ∈ T, ∃ y ∈ T,
          (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if step d c then (b : ℤ) else 0)) := by
  classical
  -- For any d < b and c : Bool:
  -- If d ∈ G, pick c_next = false (works for both c = false and c = true!).
  -- Otherwise, let s = d + (if c then 1 else 0) ≤ b.
  -- If s = b: pick any x ∈ T, y = x gives x - y = 0 = b - b * 1, so c_next = true!
  -- If s < b: pick x, y ∈ T with (x + b - y) % b = s.
  --   Since x, y < b, either x - y = s (so c_next = false) or x - y = s - b (so c_next = true)!
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx, _⟩ := hT_cov 0 (by omega)
    exact ⟨x, hx⟩
  have hex : ∀ d < b, ∀ c : Bool,
      ∃ cn : Bool, (d ∈ G → cn = false) ∧
        ∃ x ∈ T, ∃ y ∈ T,
          (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if cn then (b : ℤ) else 0) := by
    intro d hd c
    by_cases hdg : d ∈ G
    · refine ⟨false, fun _ => rfl, ?_⟩
      cases c with
      | false =>
        obtain ⟨x, hx, y, hy, hEq⟩ := (hG_good d hdg).1
        exact ⟨x, hx, y, hy, by simpa using hEq⟩
      | true =>
        obtain ⟨x, hx, y, hy, hEq⟩ := (hG_good d hdg).2
        exact ⟨x, hx, y, hy, by simpa using hEq⟩
    · let s : ℕ := d + if c then 1 else 0
      by_cases hsb : s = b
      · obtain ⟨x, hx⟩ := hT_ne
        refine ⟨true, fun h => absurd h hdg, x, hx, x, hx, ?_⟩
        have : (s : ℤ) = (b : ℤ) := by exact_mod_cast hsb
        simp only [s] at this
        cases c <;> simp at this ⊢ <;> omega
      · have hslt : s < b := by cases c <;> simp [s] at hsb ⊢ <;> omega
        obtain ⟨x, hx, y, hy, hmod⟩ := hT_cov s hslt
        have hxb := hT_sub x hx
        have hyb := hT_sub y hy
        by_cases hxy : y ≤ x
        · -- x - y ∈ [0, b), so x - y = (x + b - y) % b = s!
          have h1 : x + b - y = b + (x - y) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
          refine ⟨false, fun h => absurd h hdg, x, hx, y, hy, ?_⟩
          cases c <;> simp [s] at hmod ⊢ <;> omega
        · -- x < y, so x + b - y ∈ (0, b), hence x + b - y = s, i.e., x - y = s - b!
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          refine ⟨true, fun h => absurd h hdg, x, hx, y, hy, ?_⟩
          cases c <;> simp [s] at hmod ⊢ <;> omega
  refine ⟨fun d c => if hd : d < b then (hex d hd c).choose else false, ?_, ?_⟩
  · intro d hdg c
    by_cases hd : d < b
    · simp only [dif_pos hd]
      exact (hex d hd c).choose_spec.1 hdg
    · simp [dif_neg hd]
  · intro d hd c
    simp only [dif_pos hd]
    exact (hex d hd c).choose_spec.2

/-- Recursive carry propagation along a base-`b` digit vector. -/
private def runCarry (step : ℕ → Bool → Bool) : ∀ m : ℕ, (Fin m → ℕ) → Bool → Bool
  | 0, _, c => c
  | m + 1, d, c => runCarry step m (fun i => d i.succ) (step (d 0) c)

/-- Base-`b` word carry propagation of length `a`:
telescoping yields `evalWord x - evalWord y = r + e - c_out * b^a`,
and any single good digit forces `c_out` to agree for `e = false` and `e = true`. -/
lemma word_carry_prop (b a : ℕ) (hb : 8 ≤ b) (T G : Finset ℕ)
    (_hT_sub : ∀ x ∈ T, x < b)
    (step : ℕ → Bool → Bool)
    (hstep_G : ∀ d ∈ G, ∀ c : Bool, step d c = false)
    (hstep_ok : ∀ d < b, ∀ c : Bool,
      ∃ x ∈ T, ∃ y ∈ T,
        (x : ℤ) - y = (d : ℤ) + (if c then 1 else 0) - (if step d c then (b : ℤ) else 0)) :
    let P : Finset ℕ := (Fintype.piFinset (fun _ : Fin a => T)).image (evalWord b a)
    ∃ cOut : ℕ → Bool → Bool,
      (∀ r < b ^ a, ∀ e : Bool,
        ∃ x ∈ P, ∃ y ∈ P,
          (x : ℤ) - y = (r : ℤ) + (if e then 1 else 0) - (if cOut r e then (b ^ a : ℤ) else 0)) ∧
      (∀ r < b ^ a, (∃ i : Fin a, digitsOf b a r i ∈ G) → cOut r false = cOut r true) := by
  classical
  have hrun_sync : ∀ (m : ℕ) (d : Fin m → ℕ), (∃ i : Fin m, d i ∈ G) →
      ∀ c1 c2 : Bool, runCarry step m d c1 = runCarry step m d c2 := by
    intro m
    induction m with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro d ⟨i, hi⟩ c1 c2
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        simp only [runCarry, hstep_G (d 0) h0 c1, hstep_G (d 0) h0 c2]
      · intro j hj
        simp only [runCarry]
        exact ih (fun k => d k.succ) ⟨j, hj⟩ _ _
  have hrun_rep : ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, d i < b) → ∀ e : Bool,
      ∃ x ∈ Fintype.piFinset (fun _ : Fin m => T),
      ∃ y ∈ Fintype.piFinset (fun _ : Fin m => T),
        (evalWord b m x : ℤ) - (evalWord b m y : ℤ) =
          (evalWord b m d : ℤ) + (if e then 1 else 0) - (if runCarry step m d e then (b ^ m : ℤ) else 0) := by
    intro m
    induction m with
    | zero =>
      intro d _ e
      have hmem0 : (Fin.elim0 : Fin 0 → ℕ) ∈ Fintype.piFinset (fun _ : Fin 0 => T) := by
        rw [Fintype.mem_piFinset]; intro i; exact Fin.elim0 i
      refine ⟨Fin.elim0, hmem0, Fin.elim0, hmem0, ?_⟩
      cases e <;> simp [evalWord, runCarry]
    | succ m ih =>
      intro d hd e
      obtain ⟨x0, hx0, y0, hy0, h0⟩ := hstep_ok (d 0) (hd 0) e
      obtain ⟨xt, hxt, yt, hyt, ht⟩ := ih (fun i => d i.succ) (fun i => hd i.succ) (step (d 0) e)
      let x : Fin (m + 1) → ℕ := Fin.cons x0 xt
      let y : Fin (m + 1) → ℕ := Fin.cons y0 yt
      have hx_mem : x ∈ Fintype.piFinset (fun _ : Fin (m + 1) => T) := by
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases hx0 (fun j => (Fintype.mem_piFinset.mp hxt) j) i
      have hy_mem : y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => T) := by
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases hy0 (fun j => (Fintype.mem_piFinset.mp hyt) j) i
      refine ⟨x, hx_mem, y, hy_mem, ?_⟩
      have heval_cons : ∀ f : Fin (m + 1) → ℕ,
          (evalWord b (m + 1) f : ℤ) = (f 0 : ℤ) + (b : ℤ) * (evalWord b m (fun i => f i.succ) : ℤ) := by
        intro f
        unfold evalWord
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      have hxc : (evalWord b (m + 1) x : ℤ) = (x0 : ℤ) + (b : ℤ) * (evalWord b m xt : ℤ) := by
        simpa [x] using heval_cons x
      have hyc : (evalWord b (m + 1) y : ℤ) = (y0 : ℤ) + (b : ℤ) * (evalWord b m yt : ℤ) := by
        simpa [y] using heval_cons y
      have hdc : (evalWord b (m + 1) d : ℤ) = (d 0 : ℤ) + (b : ℤ) * (evalWord b m (fun i => d i.succ) : ℤ) :=
        heval_cons d
      rw [hxc, hyc, hdc]
      have hrc_unfold : runCarry step (m + 1) d e = runCarry step m (fun i => d i.succ) (step (d 0) e) := rfl
      rw [hrc_unfold]
      have hsub : ((x0 : ℤ) + (b : ℤ) * (evalWord b m xt : ℤ)) - ((y0 : ℤ) + (b : ℤ) * (evalWord b m yt : ℤ))
          = ((x0 : ℤ) - (y0 : ℤ)) + (b : ℤ) * ((evalWord b m xt : ℤ) - (evalWord b m yt : ℤ)) := by ring
      rw [hsub, h0, ht]
      set c1 := step (d 0) e
      set c2 := runCarry step m (fun i => d i.succ) c1
      cases c1 <;> cases c2 <;> simp <;> ring
  refine ⟨fun r e => runCarry step a (digitsOf b a r) e, ?_, ?_⟩
  · intro r hr e
    obtain ⟨x, hx, y, hy, hEq⟩ := hrun_rep a (digitsOf b a r) (digitsOf_lt b a r (by omega)) e
    rw [evalWord_digitsOf b a r (by omega) hr] at hEq
    exact ⟨evalWord b a x, Finset.mem_image_of_mem _ hx,
           evalWord b a y, Finset.mem_image_of_mem _ hy, hEq⟩
  · intro r _ hgood
    exact hrun_sync a (digitsOf b a r) hgood false true

/-- **Lemma 3 (Carry-synchronized cyclic difference basis):**
For every `η > 0` and every `V0 : ℕ`, there exist a period `v > V0` and a set `P ⊆ [v]`
with `|P| ≤ (1 + η) √v`, together with a carry map `c : ℕ → Bool → Bool` and a good set
`Good ⊆ [v]` of size `≥ (1 - η) v`, such that every `r < v` and bit `e` have `x, y ∈ P`
with `x - y = r + e - c(r, e) v`, and `c(r, false) = c(r, true)` for all `r ∈ Good`. -/
theorem lemma3_carry_basis (η : ℝ) (hη : 0 < η) (V0 : ℕ) :
    ∃ (v : ℕ) (P : Finset ℕ) (Good : Finset ℕ) (c : ℕ → Bool → Bool),
      V0 < v ∧
      (∀ x ∈ P, x < v) ∧
      (P.card : ℝ) ≤ (1 + η) * Real.sqrt v ∧
      (∀ r ∈ Good, r < v) ∧
      ((v - Good.card : ℕ) : ℝ) ≤ η * v ∧
      (∀ r < v, ∀ e : Bool, ∃ x ∈ P, ∃ y ∈ P,
        (x : ℤ) - y = (r : ℤ) + (if e then 1 else 0) - (if c r e then (v : ℤ) else 0)) ∧
      (∀ r ∈ Good, c r false = c r true) := by
  classical
  -- Step 1: Choose a ≥ 1 such that (23/24)^a ≤ η
  have hlt1 : (23 / 24 : ℝ) < 1 := by norm_num
  have hpos23 : (0 : ℝ) ≤ 23 / 24 := by norm_num
  obtain ⟨a0, ha0⟩ := exists_pow_lt_of_lt_one hη hlt1
  let a := max 1 a0
  have ha_pos : 1 ≤ a := le_max_left _ _
  have ha_bound : (23 / 24 : ℝ) ^ a ≤ η := by
    calc (23 / 24 : ℝ) ^ a ≤ (23 / 24 : ℝ) ^ a0 := pow_le_pow_of_le_one hpos23 (le_of_lt hlt1) (le_max_right _ _)
      _ ≤ η := le_of_lt ha0
  -- Step 2: Choose a prime u sufficiently large so that:
  --   (i) u ≥ 100 and b = u * (u - 1) > V0 (hence v = b^a > V0)
  --   (ii) ((u + 4 * √u + 4) / √(u*(u-1)))^a ≤ 1 + η
  -- Notice: for u ≥ 100, b = u(u-1) ≥ (u - 1)^2, so √b ≥ u - 1, and
  --   (u + 4*√u + 4) / (u - 1) = 1 + (4*√u + 5) / (u - 1) ≤ 1 + 10 / √u!
  -- Choose δ > 0 with (1 + δ)^a ≤ 1 + η, then pick u ≥ max 100 (V0 + 2) with 10 / √u ≤ δ!
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ a ≤ 1 + η := by
    have hbern : ∀ (x : ℝ), 0 ≤ x → ∀ (m : ℕ), (m : ℝ) * x ≤ 1 / 2 → (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
      intro x hx m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmx
        have hmx' : (m : ℝ) * x ≤ 1 / 2 := by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          nlinarith
        have hih := ih hmx'
        rw [pow_succ]
        have h1 : (1 + x) ^ m * (1 + x) ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) := by gcongr
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (sq_nonneg x)]
    let δ0 : ℝ := min (1 / (2 * (a : ℝ))) (η / (2 * (a : ℝ)))
    have ha_r_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by positivity)
    have h1 : (a : ℝ) * δ0 ≤ 1 / 2 := by
      have hle : δ0 ≤ 1 / (2 * (a : ℝ)) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hle ha_r_pos.le
      calc (a : ℝ) * δ0 ≤ (a : ℝ) * (1 / (2 * (a : ℝ))) := this
        _ = 1 / 2 := by field_simp [ha_r_pos.ne']
    have h2 : 2 * (a : ℝ) * δ0 ≤ η := by
      have hle : δ0 ≤ η / (2 * (a : ℝ)) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))
      calc 2 * (a : ℝ) * δ0 ≤ 2 * (a : ℝ) * (η / (2 * (a : ℝ))) := this
        _ = η := by field_simp [ha_r_pos.ne']
    exact ⟨δ0, hδ0_pos, le_trans (hbern δ0 hδ0_pos.le a h1) (by linarith)⟩
  obtain ⟨δ, hδ_pos, hδ_pow⟩ := hδ_ex
  -- Pick prime u ≥ max (max 100 (V0 + 2)) (⌈(10 / δ)^2⌉ + 4)
  let U0 : ℕ := max (max 100 (V0 + 2)) (Nat.ceil ((10 / δ) ^ 2) + 4)
  obtain ⟨u, hu_ge, hu_prime⟩ := Nat.exists_infinite_primes U0
  have hu100 : 100 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge
  have huV0 : V0 + 2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_ge
  have hu_delta : Nat.ceil ((10 / δ) ^ 2) + 4 ≤ u := le_trans (le_max_right _ _) hu_ge
  let b := u * (u - 1)
  have hu_sub1 : 99 ≤ u - 1 := by omega
  have hb_eq : b = u * (u - 1) := rfl
  have hb_ge24 : 24 ≤ b := by rw [hb_eq]; nlinarith
  have hb_ge : 8 ≤ b := by omega
  have hb_gt_V0 : V0 < b := by rw [hb_eq]; nlinarith
  let v := b ^ a
  have hv_gt_V0 : V0 < v := by
    calc V0 < b := hb_gt_V0
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ a := Nat.pow_le_pow_right (by omega) ha_pos
  -- Step 3: Build Ruzsa basis in ZMod b, lift to Finset ℕ ⊆ [0, b), apply 3-translation lemma
  obtain ⟨S_zm, hS_card, hS_cov⟩ := exists_ruzsa_cyclic_basis u hu_prime (by omega)
  let S : Finset ℕ := S_zm.image ZMod.val
  have hS_sub : ∀ x ∈ S, x < b := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    haveI : NeZero b := ⟨by omega⟩
    exact ZMod.val_lt z
  have hS_cov' : ∀ r < b, ∃ x ∈ S, ∃ y ∈ S, (x + b - y) % b = r := by
    intro r hr
    obtain ⟨z1, hz1, z2, hz2, hdiff⟩ := hS_cov (r : ZMod b)
    haveI : NeZero b := ⟨by omega⟩
    refine ⟨z1.val, Finset.mem_image_of_mem _ hz1, z2.val, Finset.mem_image_of_mem _ hz2, ?_⟩
    have hcong : (((z1.val + b - z2.val) % b : ℕ) : ZMod b) = (r : ZMod b) := by
      have hle : z2.val ≤ z1.val + b := by have := ZMod.val_lt z2; omega
      rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hdiff]
    have hval := congrArg ZMod.val hcong
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr] at hval
  obtain ⟨T, G, hT_card, hT_sub, hT_cov, hG_sub, hG_card, hG_good⟩ :=
    exists_good_translate b hb_ge24 S hS_sub hS_cov'
  obtain ⟨step, hstep_G, hstep_ok⟩ := digit_carry_step b hb_ge T G hT_sub hT_cov hG_good
  let P : Finset ℕ := (Fintype.piFinset (fun _ : Fin a => T)).image (evalWord b a)
  obtain ⟨cOut, hcOut_rep, hcOut_sync⟩ := word_carry_prop b a hb_ge T G hT_sub step hstep_G hstep_ok
  -- Define Good = {r ∈ range v | ∃ i : Fin a, digitsOf b a r i ∈ G}
  let Good : Finset ℕ := (Finset.range v).filter (fun r => ∃ i : Fin a, digitsOf b a r i ∈ G)
  refine ⟨v, P, Good, cOut, hv_gt_V0, ?_, ?_, ?_, ?_, hcOut_rep, ?_⟩
  · -- ∀ x ∈ P, x < v
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact evalWord_lt b a (by omega) d (fun i => hT_sub _ (Fintype.mem_piFinset.mp hd i))
  · -- (P.card : ℝ) ≤ (1 + η) * Real.sqrt v
    have hP_le : P.card ≤ T.card ^ a := by
      calc P.card ≤ (Fintype.piFinset (fun _ : Fin a => T)).card := Finset.card_image_le
        _ = ∏ _i : Fin a, T.card := Fintype.card_piFinset _
        _ = T.card ^ a := by simp
    have hT_le : T.card ≤ u + 4 * (Nat.sqrt u + 1) := by
      calc T.card = S.card := hT_card
        _ ≤ S_zm.card := Finset.card_image_le
        _ ≤ u + 4 * (Nat.sqrt u + 1) := hS_card
    -- Show (T.card : ℝ) / Real.sqrt b ≤ 1 + δ
    have hsqrt_b_pos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr (by positivity)
    have hratio : (T.card : ℝ) / Real.sqrt b ≤ 1 + δ := by
      have hu_r : (100 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu100
      have h1 : (T.card : ℝ) ≤ (u : ℝ) + 4 * Real.sqrt u + 4 := by
        have hs : (Nat.sqrt u : ℝ) ≤ Real.sqrt u := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt u))]
          apply Real.sqrt_le_sqrt
          rw [sq]
          exact_mod_cast Nat.sqrt_le u
        have hT' : (T.card : ℝ) ≤ (u : ℝ) + 4 * ((Nat.sqrt u : ℝ) + 1) := by exact_mod_cast hT_le
        linarith
      have h2 : (u : ℝ) - 1 ≤ Real.sqrt b := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (u : ℝ) - 1)]
        apply Real.sqrt_le_sqrt
        have hb_real : (b : ℝ) = (u : ℝ) * ((u : ℝ) - 1) := by
          have : b = u * (u - 1) := rfl
          rw [this, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        rw [hb_real]
        nlinarith
      have h3 : (4 * Real.sqrt u + 5) / ((u : ℝ) - 1) ≤ δ := by
        have hsu_pos : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr (by positivity)
        have hu_sq : (10 / δ) ^ 2 ≤ (u : ℝ) - 4 := by
          have hceil : (10 / δ) ^ 2 ≤ (Nat.ceil ((10 / δ) ^ 2) : ℝ) := Nat.le_ceil _
          have hu' : (Nat.ceil ((10 / δ) ^ 2) : ℝ) + 4 ≤ (u : ℝ) := by exact_mod_cast hu_delta
          linarith
        have h10_le : 10 / δ ≤ Real.sqrt u := by
          have : (10 / δ) ^ 2 ≤ (u : ℝ) := by linarith
          calc 10 / δ = Real.sqrt ((10 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt u := Real.sqrt_le_sqrt this
        have h45 : 4 * Real.sqrt u + 5 ≤ 10 * ((u : ℝ) - 1) / Real.sqrt u := by
          rw [le_div_iff₀ hsu_pos]
          have hsq : Real.sqrt u * Real.sqrt u = (u : ℝ) := Real.mul_self_sqrt (by positivity)
          have hsu10 : (10 : ℝ) ≤ Real.sqrt u := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
            exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hu100)
          nlinarith
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < (u : ℝ) - 1)]
        have hδ_mul : 10 ≤ δ * Real.sqrt u := (div_le_iff₀ hδ_pos).mp h10_le |> fun h => by linarith
        have h10u : 10 * ((u : ℝ) - 1) / Real.sqrt u ≤ δ * ((u : ℝ) - 1) := by
          rw [div_le_iff₀ hsu_pos]
          nlinarith
        linarith
      rw [div_le_iff₀ hsqrt_b_pos]
      have hstep1 : (u : ℝ) + 4 * Real.sqrt u + 4 = ((u : ℝ) - 1) + (4 * Real.sqrt u + 5) := by ring
      have hstep2 : 4 * Real.sqrt u + 5 ≤ δ * ((u : ℝ) - 1) :=
        (div_le_iff₀ (by linarith : (0 : ℝ) < (u : ℝ) - 1)).mp h3
      calc (T.card : ℝ) ≤ ((u : ℝ) - 1) + (4 * Real.sqrt u + 5) := by linarith
        _ ≤ (1 + δ) * ((u : ℝ) - 1) := by linarith
        _ ≤ (1 + δ) * Real.sqrt b := by nlinarith
    have hsqrt_v : Real.sqrt v = (Real.sqrt b) ^ a := by
      have hv_real : (v : ℝ) = (b : ℝ) ^ a := by exact_mod_cast rfl
      rw [hv_real]
      have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((b : ℝ) ^ k) = (Real.sqrt (b : ℝ)) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      exact hsqrt_pow a
    calc (P.card : ℝ) ≤ (T.card : ℝ) ^ a := by exact_mod_cast hP_le
      _ = ((T.card : ℝ) / Real.sqrt b) ^ a * (Real.sqrt b) ^ a := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero a hsqrt_b_pos.ne')]
      _ ≤ (1 + δ) ^ a * Real.sqrt v := by
          rw [hsqrt_v]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio a) (by positivity)
      _ ≤ (1 + η) * Real.sqrt v := by
          exact mul_le_mul_of_nonneg_right hδ_pow (Real.sqrt_nonneg _)
  · -- ∀ r ∈ Good, r < v
    intro r hr
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  · -- ((v - Good.card : ℕ) : ℝ) ≤ η * v
    -- Bad = (Finset.range v) \ Good injects into (Fin a → Finset.range b \ G) via digitsOf!
    let Bad := (Finset.range v).filter (fun r => ¬ ∃ i : Fin a, digitsOf b a r i ∈ G)
    have hcard_add : Good.card + Bad.card = v := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range v)
        (p := fun r => ∃ i : Fin a, digitsOf b a r i ∈ G)
      simpa [Good, Bad, Finset.card_range] using h
    have hsub_eq : v - Good.card = Bad.card := by omega
    rw [hsub_eq]
    let BadDigits := Fintype.piFinset (fun _ : Fin a => Finset.range b \ G)
    have hBad_le : Bad.card ≤ BadDigits.card := by
      have hsub : Bad ⊆ BadDigits.image (evalWord b a) := by
        intro r hr
        have hr_lt : r < b ^ a := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr_ng : ∀ i : Fin a, digitsOf b a r i ∉ G := by
          simpa using (Finset.mem_filter.mp hr).2
        refine Finset.mem_image.mpr ⟨digitsOf b a r, ?_, evalWord_digitsOf b a r (by omega) hr_lt⟩
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (digitsOf_lt b a r (by omega) i), hr_ng i⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hBadDigits_card : BadDigits.card = (b - G.card) ^ a := by
      have hG_sub_rng : G ⊆ Finset.range b := fun r hr => Finset.mem_range.mpr (hG_sub r hr)
      have hsdiff : (Finset.range b \ G).card = b - G.card := by
        rw [Finset.card_sdiff_of_subset hG_sub_rng, Finset.card_range]
      simp [BadDigits, Fintype.card_piFinset, hsdiff]
    have hfrac : ((b - G.card : ℕ) : ℝ) / (b : ℝ) ≤ 23 / 24 := by
      have hG_le_b : G.card ≤ b := by
        have hsub : G ⊆ Finset.range b := fun r hr => Finset.mem_range.mpr (hG_sub r hr)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))]
      have hG_r : (b : ℝ) ≤ 24 * (G.card : ℝ) := by exact_mod_cast hG_card
      rw [Nat.cast_sub hG_le_b]
      linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hv_real : (v : ℝ) = (b : ℝ) ^ a := by exact_mod_cast rfl
    calc (Bad.card : ℝ) ≤ ((b - G.card : ℕ) : ℝ) ^ a := by
          have h1 : Bad.card ≤ (b - G.card) ^ a := hBad_le.trans (le_of_eq hBadDigits_card)
          exact_mod_cast h1
      _ = (((b - G.card : ℕ) : ℝ) / (b : ℝ)) ^ a * (b : ℝ) ^ a := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero a hb_pos.ne')]
      _ ≤ (23 / 24 : ℝ) ^ a * (v : ℝ) := by
          rw [hv_real]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac a) (by positivity)
      _ ≤ η * v := mul_le_mul_of_nonneg_right ha_bound (by positivity)
  · -- ∀ r ∈ Good, cOut r false = cOut r true
    intro r hr
    have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_g := (Finset.mem_filter.mp hr).2
    exact hcOut_sync r hr_lt hr_g

end AutocorrRulers.FoldingAndPatching
