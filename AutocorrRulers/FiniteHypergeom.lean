import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Finite-Sum Hypergeometric Mean, Variance, and Chebyshev Concentration

Proves without `MeasureTheory` that for independent uniform fixed-size subsets
`Y j ⊆ G` of size `κ j ≤ |G|` (`j : Fin n`) and arbitrary target subsets `T j ⊆ G`:
1. Exact mean: `E[∑ j, |Y j ∩ T j|] = ∑ j, (κ j / |G|) * |T j|`.
2. Negative-covariance variance bound: `Var(∑ j, |Y j ∩ T j|) ≤ E[∑ j, |Y j ∩ T j|]`.
3. Chebyshev tail bound: if `E[Z] ≥ (1 + ε) * q` (`0 < ε ≤ 1`, `0 < q`), then
   `Pr[Z ≤ q] ≤ 4 / (ε² * q)`.
-/

noncomputable section

open scoped BigOperators

namespace AutocorrRulers.FiniteHypergeom

/-- Uniform space of `k`-element subsets of a finite type `G`. -/
abbrev KSub (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) :=
  { A : Finset G // A.card = k }

instance instFintypeKSub (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) :
    Fintype (KSub G k) :=
  Fintype.ofFinset ((Finset.univ : Finset G).powersetCard k) (fun A => by
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]; rfl)

lemma card_KSub (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) :
    Fintype.card (KSub G k) = (Fintype.card G).choose k := by
  have h1 : Fintype.card (KSub G k) = ((Finset.univ : Finset G).powersetCard k).card := by
    exact Fintype.card_ofFinset ((Finset.univ : Finset G).powersetCard k) _
  rw [h1, Finset.card_powersetCard, Finset.card_univ]

lemma card_KSub_pos (G : Type*) [Fintype G] [DecidableEq G] {k : ℕ} (hk : k ≤ Fintype.card G) :
    0 < Fintype.card (KSub G k) := by
  rw [card_KSub]
  exact Nat.choose_pos hk

/-- Number of `k`-subsets of `G` containing a given element `x : G`. -/
lemma card_KSub_mem {G : Type*} [Fintype G] [DecidableEq G] (k : ℕ) (x : G) :
    ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card * Fintype.card G =
      k * Fintype.card (KSub G k) := by
  classical
  -- Double count pairs `(A, y)` with `A ∈ KSub G k` and `y ∈ A.1`!
  -- By symmetry of `G` (transpositions swap `x` and `y`), every `y : G` has the same count!
  have hsymm : ∀ y : G,
      ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card =
      ((Finset.univ : Finset (KSub G k)).filter (fun A => y ∈ A.1)).card := by
    intro y
    let e : G ≃ G := Equiv.swap x y
    apply Finset.card_bij (fun A _ => ⟨A.1.map e.toEmbedding, by rw [Finset.card_map]; exact A.2⟩)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact Finset.mem_map.mpr ⟨x, hA, Equiv.swap_apply_left x y⟩
    · intro A1 _ A2 _ hEq
      have h1 : A1.1.map e.toEmbedding = A2.1.map e.toEmbedding := congrArg Subtype.val hEq
      ext z
      have hz := Finset.ext_iff.mp h1 (e z)
      simpa [Finset.mem_map_equiv] using hz
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨⟨B.1.map e.symm.toEmbedding, by rw [Finset.card_map]; exact B.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_map.mpr ⟨y, hB, by simp [e]⟩
      · ext z
        simp [e, Finset.mem_map_equiv]
  have hdouble : ∑ y : G, ((Finset.univ : Finset (KSub G k)).filter (fun A => y ∈ A.1)).card =
      ∑ A : KSub G k, A.1.card := by
    calc ∑ y : G, ((Finset.univ : Finset (KSub G k)).filter (fun A => y ∈ A.1)).card
        = ∑ y : G, ∑ A : KSub G k, (if y ∈ A.1 then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl; intro y _; simp [Finset.sum_boole]
      _ = ∑ A : KSub G k, ∑ y : G, (if y ∈ A.1 then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ A : KSub G k, A.1.card := by
            apply Finset.sum_congr rfl
            intro A _
            rw [Finset.sum_boole]
            simp only [Nat.cast_id]
            congr 1; ext y; simp
  have hlhs : ∑ y : G, ((Finset.univ : Finset (KSub G k)).filter (fun A => y ∈ A.1)).card =
      ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card * Fintype.card G := by
    have hcongr : ∀ y ∈ (Finset.univ : Finset G),
        ((Finset.univ : Finset (KSub G k)).filter (fun A => y ∈ A.1)).card =
        ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card :=
      fun y _ => (hsymm y).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hrhs : ∑ A : KSub G k, A.1.card = k * Fintype.card (KSub G k) := by
    have hcongr : ∀ A ∈ (Finset.univ : Finset (KSub G k)), A.1.card = k := fun A _ => A.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- Number of `k`-subsets of `G` containing two distinct elements `x ≠ y` in `G`. -/
lemma card_KSub_mem_pair {G : Type*} [Fintype G] [DecidableEq G] (k : ℕ) {x y : G} (hxy : x ≠ y) :
    ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1 ∧ y ∈ A.1)).card *
      (Fintype.card G * (Fintype.card G - 1)) =
      k * (k - 1) * Fintype.card (KSub G k) := by
  classical
  -- Symmetry on ordered distinct pairs `(u, v)` (`u ≠ v`)
  let P : Finset (G × G) := (Finset.univ : Finset (G × G)).filter (fun p => p.1 ≠ p.2)
  have hP_card : P.card = Fintype.card G * (Fintype.card G - 1) := by
    have h1 : P = Finset.offDiag (Finset.univ : Finset G) := by
      ext ⟨a, b⟩; simp [P, Finset.mem_offDiag]
    rw [h1, Finset.offDiag_card, Finset.card_univ]
    cases hG : Fintype.card G with
    | zero => simp
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  have hsymm : ∀ p ∈ P,
      ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1 ∧ y ∈ A.1)).card =
      ((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card := by
    intro ⟨u, v⟩ huv
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    -- Construct a bijection `e : G ≃ G` mapping `x ↦ u` and `y ↦ v`
    let e1 : G ≃ G := Equiv.swap x u
    let y' : G := e1 y
    have hy'u : y' ≠ u := by
      intro hEq
      have := e1.injective (hEq.trans (Equiv.swap_apply_left x u).symm)
      exact hxy this.symm
    let e2 : G ≃ G := Equiv.swap y' v
    let e : G ≃ G := e1.trans e2
    have hex : e x = u := by
      change e2 (e1 x) = u
      have h1 : e1 x = u := Equiv.swap_apply_left x u
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne hy'u.symm huv
    have hey : e y = v := by
      change e2 (e1 y) = v
      exact Equiv.swap_apply_left y' v
    apply Finset.card_bij (fun A _ => ⟨A.1.map e.toEmbedding, by rw [Finset.card_map]; exact A.2⟩)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact ⟨Finset.mem_map.mpr ⟨x, hA.1, hex⟩, Finset.mem_map.mpr ⟨y, hA.2, hey⟩⟩
    · intro A1 _ A2 _ hEq
      have h1 : A1.1.map e.toEmbedding = A2.1.map e.toEmbedding := congrArg Subtype.val hEq
      ext z
      have hz := Finset.ext_iff.mp h1 (e z)
      simpa [Finset.mem_map_equiv] using hz
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨⟨B.1.map e.symm.toEmbedding, by rw [Finset.card_map]; exact B.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_map.mpr ⟨u, hB.1, by change e.symm u = x; rw [← hex, e.symm_apply_apply]⟩,
               Finset.mem_map.mpr ⟨v, hB.2, by change e.symm v = y; rw [← hey, e.symm_apply_apply]⟩⟩
      · ext z; simp [Finset.mem_map_equiv]
  have hdouble : ∑ p ∈ P, ((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card =
      ∑ A : KSub G k, A.1.offDiag.card := by
    calc ∑ p ∈ P, ((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card
        = ∑ p ∈ P, ∑ A : KSub G k, (if p.1 ∈ A.1 ∧ p.2 ∈ A.1 then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl; intro p _; simp [Finset.sum_boole]
      _ = ∑ A : KSub G k, ∑ p ∈ P, (if p.1 ∈ A.1 ∧ p.2 ∈ A.1 then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ A : KSub G k, A.1.offDiag.card := by
            apply Finset.sum_congr rfl
            intro A _
            rw [Finset.sum_boole]
            simp only [Nat.cast_id]
            congr 1
            ext ⟨a, b⟩
            simp [P, Finset.mem_offDiag]
            tauto
  have hlhs : ∑ p ∈ P, ((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card =
      ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1 ∧ y ∈ A.1)).card *
      (Fintype.card G * (Fintype.card G - 1)) := by
    have hcongr : ∀ p ∈ P,
        ((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card =
        ((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1 ∧ y ∈ A.1)).card :=
      fun p hp => (hsymm p hp).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hP_card, smul_eq_mul, mul_comm]
  have hrhs : ∑ A : KSub G k, A.1.offDiag.card = k * (k - 1) * Fintype.card (KSub G k) := by
    have hcongr : ∀ A ∈ (Finset.univ : Finset (KSub G k)), A.1.offDiag.card = k * (k - 1) := by
      intro A _
      rw [Finset.offDiag_card, A.2]
      cases k with
      | zero => simp
      | succ m =>
        have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
          rw [Nat.mul_succ, Nat.add_sub_cancel]
        simpa using this
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- Single-height hypergeometric mean:
`E[|A ∩ T|] = (k / |G|) * |T|`. -/
lemma hypergeom_mean {G : Type*} [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : k ≤ Fintype.card G) (hG : 0 < Fintype.card G) (T : Finset G) :
    (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ)) / (Fintype.card (KSub G k) : ℝ) =
      ((k : ℝ) / (Fintype.card G : ℝ)) * (T.card : ℝ) := by
  have hKpos : (0 : ℝ) < (Fintype.card (KSub G k) : ℝ) := Nat.cast_pos.mpr (card_KSub_pos G hk)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG
  have hsum : (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ)) =
      ∑ x ∈ T, (((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card : ℝ) := by
    calc (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ))
        = ∑ A : KSub G k, ∑ x ∈ T, (if x ∈ A.1 then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
            congr 2; exact Finset.inter_comm A.1 T
      _ = ∑ x ∈ T, ∑ A : KSub G k, (if x ∈ A.1 then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ x ∈ T, (((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card : ℝ) := by
            apply Finset.sum_congr rfl; intro x _; simp [Finset.sum_boole]
  rw [hsum]
  have hterm : ∀ x ∈ T,
      (((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card : ℝ) =
        ((k : ℝ) / (Fintype.card G : ℝ)) * (Fintype.card (KSub G k) : ℝ) := by
    intro x _
    have hnat : (((Finset.univ : Finset (KSub G k)).filter (fun A => x ∈ A.1)).card : ℝ) *
        (Fintype.card G : ℝ) = (k : ℝ) * (Fintype.card (KSub G k) : ℝ) := by
      exact_mod_cast card_KSub_mem k x
    field_simp [hGpos.ne']
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  field_simp [hKpos.ne', hGpos.ne']

/-- Single-height hypergeometric variance bound (negative covariance of sampling without replacement):
`E[(|A ∩ T| - μ)²] ≤ μ`, where `μ = (k / |G|) * |T|`. -/
lemma hypergeom_var_le_mean {G : Type*} [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : k ≤ Fintype.card G) (hG : 0 < Fintype.card G) (T : Finset G) :
    let μ := ((k : ℝ) / (Fintype.card G : ℝ)) * (T.card : ℝ)
    (∑ A : KSub G k, (((A.1 ∩ T).card : ℝ) - μ) ^ 2) / (Fintype.card (KSub G k) : ℝ) ≤ μ := by
  intro μ
  have hKpos : (0 : ℝ) < (Fintype.card (KSub G k) : ℝ) := Nat.cast_pos.mpr (card_KSub_pos G hk)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG
  have hmean := hypergeom_mean k hk hG T
  -- Expand E[(X - μ)²] = E[X²] - μ²
  have hexpand : (∑ A : KSub G k, (((A.1 ∩ T).card : ℝ) - μ) ^ 2) / (Fintype.card (KSub G k) : ℝ) =
      (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ) ^ 2) / (Fintype.card (KSub G k) : ℝ) - μ ^ 2 := by
    have h1 : ∑ A : KSub G k, (((A.1 ∩ T).card : ℝ) - μ) ^ 2 =
        (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ) ^ 2) -
        2 * μ * (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ)) +
        (Fintype.card (KSub G k) : ℝ) * μ ^ 2 := by
      have hsq : ∀ A : KSub G k, (((A.1 ∩ T).card : ℝ) - μ) ^ 2 =
          ((A.1 ∩ T).card : ℝ) ^ 2 - 2 * μ * ((A.1 ∩ T).card : ℝ) + μ ^ 2 := fun A => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1]
    have hsum_eq : ∑ A : KSub G k, ((A.1 ∩ T).card : ℝ) = μ * (Fintype.card (KSub G k) : ℝ) := by
      exact (div_eq_iff hKpos.ne').mp hmean
    rw [hsum_eq]
    field_simp [hKpos.ne']
    ring
  rw [hexpand]
  -- Bound E[X²] ≤ μ + μ²!
  -- X² = X + |offDiag(A ∩ T)|
  have hsq_split : ∑ A : KSub G k, ((A.1 ∩ T).card : ℝ) ^ 2 =
      (∑ A : KSub G k, ((A.1 ∩ T).card : ℝ)) +
      ∑ p ∈ T.offDiag, (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) := by
    have h1 : ∀ A : KSub G k, ((A.1 ∩ T).card : ℝ) ^ 2 =
        ((A.1 ∩ T).card : ℝ) + ∑ p ∈ T.offDiag, (if p.1 ∈ A.1 ∧ p.2 ∈ A.1 then (1 : ℝ) else 0) := by
      intro A
      have hfilt : (T.offDiag.filter (fun p => p.1 ∈ A.1 ∧ p.2 ∈ A.1)) = (A.1 ∩ T).offDiag := by
        ext ⟨a, b⟩
        simp [Finset.mem_offDiag, Finset.mem_inter]
        tauto
      rw [Finset.sum_boole, hfilt]
      have hnat : (A.1 ∩ T).card ^ 2 = (A.1 ∩ T).card + (A.1 ∩ T).offDiag.card := by
        rw [Finset.offDiag_card, sq]
        have hle : (A.1 ∩ T).card ≤ (A.1 ∩ T).card * (A.1 ∩ T).card := Nat.le_mul_self _
        omega
      exact_mod_cast hnat
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp [Finset.sum_boole]
  -- Bound each off-diagonal pair count by (k / |G|)² * |KSub G k|
  have hoff_le : ∀ p ∈ T.offDiag,
      (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) ≤
        ((k : ℝ) / (Fintype.card G : ℝ)) ^ 2 * (Fintype.card (KSub G k) : ℝ) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hG2 : 2 ≤ Fintype.card G := by
      have : ({p.1, p.2} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
      rw [Finset.card_pair hpne] at this
      exact this
    have hnat := card_KSub_mem_pair k hpne
    have hreal : (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) *
        ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (Fintype.card (KSub G k) : ℝ) := by
      have hG1 : 1 ≤ Fintype.card G := by omega
      have hsubG : ((Fintype.card G - 1 : ℕ) : ℝ) = (Fintype.card G : ℝ) - 1 := by
        rw [Nat.cast_sub hG1, Nat.cast_one]
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this
      rw [hsubG] at this
      exact this
    have hG1_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG2
      linarith
    have hk_sub : ((k - 1 : ℕ) : ℝ) * (Fintype.card G : ℝ) ≤ (k : ℝ) * ((Fintype.card G : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        have hm : (m + 1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hk
        push_cast
        nlinarith
    have hmul_le : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (Fintype.card G : ℝ) ≤
        (k : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hden_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1) := by positivity
    rw [div_pow]
    have hgoal : (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) *
        ((Fintype.card G : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1)) ≤
        (k : ℝ) ^ 2 * (Fintype.card (KSub G k) : ℝ) * ((Fintype.card G : ℝ) - 1) := by
      calc (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) *
              ((Fintype.card G : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1))
          = ((((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) *
              ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))) * (Fintype.card G : ℝ) := by ring
        _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (Fintype.card (KSub G k) : ℝ) * (Fintype.card G : ℝ) := by rw [hreal]
        _ = ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (Fintype.card G : ℝ)) * (Fintype.card (KSub G k) : ℝ) := by ring
        _ ≤ ((k : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1)) * (Fintype.card (KSub G k) : ℝ) :=
            mul_le_mul_of_nonneg_right hmul_le hKpos.le
        _ = (k : ℝ) ^ 2 * (Fintype.card (KSub G k) : ℝ) * ((Fintype.card G : ℝ) - 1) := by ring
    have hdiv := (le_div_iff₀ hden_pos).mpr hgoal
    have hrhs_eq : (k : ℝ) ^ 2 * (Fintype.card (KSub G k) : ℝ) * ((Fintype.card G : ℝ) - 1) /
        ((Fintype.card G : ℝ) ^ 2 * ((Fintype.card G : ℝ) - 1)) =
        (k : ℝ) ^ 2 / (Fintype.card G : ℝ) ^ 2 * (Fintype.card (KSub G k) : ℝ) := by
      field_simp [hGpos.ne', hG1_pos.ne']
    rwa [hrhs_eq] at hdiv
  have hsum_off : ∑ p ∈ T.offDiag,
      (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ) ≤
      μ ^ 2 * (Fintype.card (KSub G k) : ℝ) := by
    calc ∑ p ∈ T.offDiag,
            (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ)
        ≤ ∑ _p ∈ T.offDiag, ((k : ℝ) / (Fintype.card G : ℝ)) ^ 2 * (Fintype.card (KSub G k) : ℝ) :=
          Finset.sum_le_sum hoff_le
      _ = (T.offDiag.card : ℝ) * (((k : ℝ) / (Fintype.card G : ℝ)) ^ 2 * (Fintype.card (KSub G k) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T.card : ℝ) ^ 2 * (((k : ℝ) / (Fintype.card G : ℝ)) ^ 2 * (Fintype.card (KSub G k) : ℝ)) := by
          have hT : (T.offDiag.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
            have : T.offDiag.card ≤ T.card * T.card := by
              rw [Finset.offDiag_card]; exact Nat.sub_le _ _
            exact_mod_cast (by rwa [← sq] at this)
          exact mul_le_mul_of_nonneg_right hT (by positivity)
      _ = μ ^ 2 * (Fintype.card (KSub G k) : ℝ) := by dsimp [μ]; ring
  rw [hsq_split, add_div, hmean]
  have hdiv_off : (∑ p ∈ T.offDiag,
      (((Finset.univ : Finset (KSub G k)).filter (fun A => p.1 ∈ A.1 ∧ p.2 ∈ A.1)).card : ℝ)) /
      (Fintype.card (KSub G k) : ℝ) ≤ μ ^ 2 := by
    rw [div_le_iff₀ hKpos]
    exact hsum_off
  linarith

/-- Product sample space across `n` heights `j : Fin n`. -/
abbrev ProdSample (G : Type*) [Fintype G] [DecidableEq G] {n : ℕ} (κ : Fin n → ℕ) :=
  (j : Fin n) → KSub G (κ j)

/-- Product-space expectation of a sum of coordinate functions equals the sum of coordinate expectations,
and variance equals the sum of coordinate variances (exact finite-sum independence!). -/
lemma prod_sum_chebyshev
    {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (κ : Fin n → ℕ) (hκ : ∀ j, κ j ≤ Fintype.card G) (hG : 0 < Fintype.card G)
    (T : Fin n → Finset G)
    (q : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 < (q : ℝ))
    (hmean_ge : (1 + ε) * (q : ℝ) ≤ ∑ j : Fin n, ((κ j : ℝ) / (Fintype.card G : ℝ)) * ((T j).card : ℝ)) :
    let Ω := ProdSample G κ
    let Z : Ω → ℕ := fun Y => ∑ j : Fin n, ((Y j).1 ∩ T j).card
    (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      4 / (ε ^ 2 * (q : ℝ)) := by
  classical
  intro Ω Z
  let μ : Fin n → ℝ := fun j => ((κ j : ℝ) / (Fintype.card G : ℝ)) * ((T j).card : ℝ)
  let M : ℝ := ∑ j : Fin n, μ j
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    haveI : ∀ j : Fin n, Nonempty (KSub G (κ j)) :=
      fun j => Fintype.card_pos_iff.mp (card_KSub_pos G (hκ j))
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : ∀ j : Fin n, (0 : ℝ) < (Fintype.card (KSub G (κ j)) : ℝ) :=
    fun j => Nat.cast_pos.mpr (card_KSub_pos G (hκ j))
  -- Helper: average over product `Ω` of a function depending only on coordinate `j`
  have havg_coord : ∀ (j : Fin n) (f : KSub G (κ j) → ℝ),
      (∑ Y : Ω, f (Y j)) / (Fintype.card Ω : ℝ) =
        (∑ A : KSub G (κ j), f A) / (Fintype.card (KSub G (κ j)) : ℝ) := by
    intro j f
    -- Factor `Ω ≃ KSub G (κ j) × ((i : {i : Fin n // i ≠ j}) → KSub G (κ i))`
    let g : (i : Fin n) → KSub G (κ i) → ℝ := fun i A => if h : i = j then f (h ▸ A) else 1
    have hprod_eq : ∀ Y : Ω, f (Y j) = ∏ i : Fin n, g i (Y i) := by
      intro Y
      rw [Finset.prod_eq_single j]
      · simp [g]
      · intro i _ hij; simp [g, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    have hcard : (Fintype.card Ω : ℝ) = ∏ i : Fin n, (Fintype.card (KSub G (κ i)) : ℝ) := by
      rw [Fintype.card_pi, Nat.cast_prod]
    rw [hcard, ← Finset.prod_div_distrib, Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hij
      simp only [g, dif_neg hij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self (hK_pos i).ne'
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Helper: average over `Ω` of product of two DIFFERENT zero-mean coordinate functions is 0!
  have havg_cross : ∀ (j1 j2 : Fin n) (hne : j1 ≠ j2)
      (f1 : KSub G (κ j1) → ℝ) (f2 : KSub G (κ j2) → ℝ),
      (∑ A : KSub G (κ j1), f1 A) = 0 →
      (∑ Y : Ω, f1 (Y j1) * f2 (Y j2)) = 0 := by
    intro j1 j2 hne f1 f2 hf1
    let g : (i : Fin n) → KSub G (κ i) → ℝ := fun i A =>
      if h1 : i = j1 then f1 (h1 ▸ A) else if h2 : i = j2 then f2 (h2 ▸ A) else 1
    have hprod_eq : ∀ Y : Ω, f1 (Y j1) * f2 (Y j2) = ∏ i : Fin n, g i (Y i) := by
      intro Y
      have h1 : ∏ i : Fin n, g i (Y i) =
          g j1 (Y j1) * ∏ i ∈ Finset.univ.erase j1, g i (Y i) :=
        (Finset.mul_prod_erase Finset.univ (fun i => g i (Y i)) (Finset.mem_univ j1)).symm
      rw [h1]
      have h2 : ∏ i ∈ Finset.univ.erase j1, g i (Y i) = g j2 (Y j2) := by
        rw [Finset.prod_eq_single j2]
        · intro i hi hij2
          have hij1 : i ≠ j1 := (Finset.mem_erase.mp hi).1
          simp [g, hij1, hij2]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩) h
      rw [h2]
      simp [g, hne.symm]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_zero (Finset.mem_univ j1)
    simpa [g] using hf1
  -- Centered coordinate functions
  let c : (j : Fin n) → KSub G (κ j) → ℝ := fun j A => ((A.1 ∩ T j).card : ℝ) - μ j
  have hc_mean0 : ∀ j : Fin n, ∑ A : KSub G (κ j), c j A = 0 := by
    intro j
    have hm := hypergeom_mean (κ j) (hκ j) hG (T j)
    have h1 : ∑ A : KSub G (κ j), c j A =
        (∑ A : KSub G (κ j), ((A.1 ∩ T j).card : ℝ)) - (Fintype.card (KSub G (κ j)) : ℝ) * μ j := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ A : KSub G (κ j), ((A.1 ∩ T j).card : ℝ) = μ j * (Fintype.card (KSub G (κ j)) : ℝ) := by
      exact (div_eq_iff (hK_pos j).ne').mp hm
    linarith
  -- Variance of Z = ∑ j, Var(X_j) ≤ ∑ j, μ j = M
  have hvar_le : (∑ Y : Ω, ((Z Y : ℝ) - M) ^ 2) / (Fintype.card Ω : ℝ) ≤ M := by
    have hZ_sub : ∀ Y : Ω, (Z Y : ℝ) - M = ∑ j : Fin n, c j (Y j) := by
      intro Y
      simp only [Z, M, c, Nat.cast_sum, Finset.sum_sub_distrib]
    simp_rw [hZ_sub]
    have hsq_sum : ∀ Y : Ω, (∑ j : Fin n, c j (Y j)) ^ 2 =
        ∑ j1 : Fin n, ∑ j2 : Fin n, c j1 (Y j1) * c j2 (Y j2) := by
      intro Y
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j1 _; rw [Finset.mul_sum]
    simp_rw [hsq_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ j1 : Fin n, ∑ Y : Ω, ∑ j2 : Fin n, c j1 (Y j1) * c j2 (Y j2) =
        ∑ j1 : Fin n, ∑ Y : Ω, (c j1 (Y j1)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j1 _
      rw [Finset.sum_comm, Finset.sum_eq_single j1]
      · simp_rw [sq]
      · intro j2 _ hj2
        exact havg_cross j1 j2 hj2.symm (c j1) (c j2) (hc_mean0 j1)
      · intro h; exact absurd (Finset.mem_univ j1) h
    rw [hinner, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [havg_coord j (fun A => (c j A) ^ 2)]
    exact hypergeom_var_le_mean (κ j) (hκ j) hG (T j)
  -- Chebyshev step: whenever Z Y ≤ q, ((Z Y : ℝ) - M)² ≥ (ε/2 * M)²
  have hM_pos : 0 < M := by linarith [mul_pos (by linarith : (0 : ℝ) < 1 + ε) hq]
  have hcheb_pt : ∀ Y ∈ (Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q),
      (ε / 2 * M) ^ 2 ≤ ((Z Y : ℝ) - M) ^ 2 := by
    intro Y hY
    have hZq : (Z Y : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hY).2
    have hgap : ε / 2 * M ≤ M - (Z Y : ℝ) := by
      have h1 : (1 + ε) * (q : ℝ) ≤ M := hmean_ge
      have h2 : (1 + ε) * (ε / 2 * M) ≤ ε * M := by
        have : (1 + ε) * (ε / 2) ≤ ε := by nlinarith
        nlinarith
      nlinarith
    have hnn : 0 ≤ ε / 2 * M := mul_nonneg (by linarith) hM_pos.le
    nlinarith [sq_nonneg ((M - (Z Y : ℝ)) - ε / 2 * M)]
  have hsum_filt : (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) * (ε / 2 * M) ^ 2 ≤
      ∑ Y : Ω, ((Z Y : ℝ) - M) ^ 2 := by
    calc (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) * (ε / 2 * M) ^ 2
        = ∑ _Y ∈ (Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q), (ε / 2 * M) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ (Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q), ((Z Y : ℝ) - M) ^ 2 :=
            Finset.sum_le_sum hcheb_pt
      _ ≤ ∑ Y : Ω, ((Z Y : ℝ) - M) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun Y => sq_nonneg _)
  have hdiv : (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) / (Fintype.card Ω : ℝ) *
      (ε / 2 * M) ^ 2 ≤ M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΩ_pos]
    calc (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) * (ε / 2 * M) ^ 2
        ≤ ∑ Y : Ω, ((Z Y : ℝ) - M) ^ 2 := hsum_filt
      _ ≤ M * (Fintype.card Ω : ℝ) := (div_le_iff₀ hΩ_pos).mp hvar_le
  have hpos1 : 0 < (ε / 2 * M) ^ 2 := sq_pos_of_pos (mul_pos (by linarith) hM_pos)
  have hbound1 : (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      4 / (ε ^ 2 * M) := by
    have h2 : (((Finset.univ : Finset Ω).filter (fun Y => Z Y ≤ q)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        M / (ε / 2 * M) ^ 2 := (le_div_iff₀ hpos1).mpr hdiv
    have heq : M / (ε / 2 * M) ^ 2 = 4 / (ε ^ 2 * M) := by
      field_simp [hε0.ne', hM_pos.ne']; ring
    rwa [heq] at h2
  have hMq : (q : ℝ) ≤ M := by nlinarith
  have hbound2 : 4 / (ε ^ 2 * M) ≤ 4 / (ε ^ 2 * (q : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hε0) hq)
    exact mul_le_mul_of_nonneg_left hMq (sq_nonneg ε)
  exact hbound1.trans hbound2

end AutocorrRulers.FiniteHypergeom
