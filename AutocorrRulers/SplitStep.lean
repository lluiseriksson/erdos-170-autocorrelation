import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import AutocorrRulers.CarryFolding
import AutocorrRulers.HyperplaneCover
import AutocorrRulers.RuzsaSplit
import AutocorrRulers.Profile
import AutocorrRulers.FiniteHypergeom

/-!
# The Ruzsa-Split Infinitesimal Inductive Step

Given a labeled set `(S, E)` in `[n] × G` dominating profile `β`, a target partner profile `ω`
satisfying `C_+(β, ω)(i, e) ≥ 1 + ε` and `C_-(β, ω)(i, e) ≥ 1 + ε` for all `i < ν, e ∈ {0, 1}`,
a prime `p0 ≥ 5` with split `aR + bR = p0 - 1` (`α = aR / √M`, `γ = bR / √M`, `M = p0 (p0 - 1)`),
and a prime `q`, constructs a new labeled set `(S', E')` in `[n] × (G × RuzsaGroup p0 × (Fin (2*h) → ZMod q))`
satisfying:
1. `Dominates S' ((β.smul α).add (ω.smul γ)) m ℓ U'`,
2. `|S'| / U' ≤ α * (|S| / U) + γ * (|ω| + n / (U * q))`,
3. `|E'| / (n * |G'|) ≤ α² * (|E| / (n * |G|)) + γ² + 2 / (p0 - 1) + 1 / n + 2 * α * γ * (2 * ℓ / m + 8 / (ε² * q))`.
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.CarryFolding AutocorrRulers.HyperplaneCover
open AutocorrRulers.RuzsaSplit AutocorrRulers.Profile AutocorrRulers.Profile.HeightProfile AutocorrRulers.FiniteHypergeom

namespace AutocorrRulers.SplitStep

/-- Target real fibre size for partner profile `ω` at height `j < ν * m`. -/
def partnerTarget {ν : ℕ} (ω : HeightProfile ν) (m ℓ : ℕ) (U : ℝ) (q : ℕ) (j : Fin (ν * m)) : ℝ :=
  ω.binAt (j.1 / m) * (U * (q : ℝ)) / (m : ℝ) +
  (if j.1 < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) +
  (if ν * m - ℓ ≤ j.1 then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)

/-- Integer partner fibre size `κ j = ⌈partnerTarget j⌉`. -/
def partnerKappa {ν : ℕ} (ω : HeightProfile ν) (m ℓ : ℕ) (U : ℝ) (q : ℕ) (j : Fin (ν * m)) : ℕ :=
  Nat.ceil (partnerTarget ω m ℓ U q j)

lemma partnerTarget_nonneg {ν : ℕ} (ω : HeightProfile ν) (m ℓ : ℕ) {U : ℝ} (hU : 0 ≤ U)
    (q : ℕ) (j : Fin (ν * m)) :
    0 ≤ partnerTarget ω m ℓ U q j := by
  unfold partnerTarget
  have h1 : 0 ≤ ω.binAt (j.1 / m) * (U * (q : ℝ)) / (m : ℝ) :=
    div_nonneg (mul_nonneg (ω.binAt_nonneg _) (mul_nonneg hU (Nat.cast_nonneg q))) (Nat.cast_nonneg m)
  have h2 : 0 ≤ if j.1 < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
    split_ifs
    · exact div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
    · exact le_rfl
  have h3 : 0 ≤ if ν * m - ℓ ≤ j.1 then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
    split_ifs
    · exact div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
    · exact le_rfl
  linarith

lemma partnerTarget_le_partnerKappa {ν : ℕ} (ω : HeightProfile ν) (m ℓ : ℕ) (U : ℝ) (q : ℕ)
    (j : Fin (ν * m)) :
    partnerTarget ω m ℓ U q j ≤ (partnerKappa ω m ℓ U q j : ℝ) :=
  Nat.le_ceil _

lemma partnerKappa_le_of_bound {ν : ℕ} (ω : HeightProfile ν) (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    {U : ℝ} (hU : 0 ≤ U) (q N : ℕ)
    (hbound : ω.mass * U * (q : ℝ) / (ℓ : ℝ) + 1 ≤ (N : ℝ)) (j : Fin (ν * m)) :
    partnerKappa ω m ℓ U q j ≤ N := by
  unfold partnerKappa
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_ℓ : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
  have hU_q : 0 ≤ U * (q : ℝ) := mul_nonneg hU (Nat.cast_nonneg q)
  have ht_le : partnerTarget ω m ℓ U q j ≤ ω.mass * U * (q : ℝ) / (ℓ : ℝ) := by
    unfold partnerTarget
    have hbin_le : ω.binAt (j.1 / m) * (U * (q : ℝ)) / (m : ℝ) ≤
        ω.binAt (j.1 / m) * (U * (q : ℝ)) / (ℓ : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (ω.binAt_nonneg _) hU_q) hℓpos hm_ge_ℓ
    have h2 : (if j.1 < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) ≤
        ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ω.hatomL hU_q) hℓpos.le
    have h3 : (if ν * m - ℓ ≤ j.1 then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) ≤
        ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ω.hatomR hU_q) hℓpos.le
    have hsum_le : ω.binAt (j.1 / m) + ω.atomL + ω.atomR ≤ ω.mass := by
      unfold HeightProfile.mass HeightProfile.binAt
      split_ifs with hlt
      · have hsingle : ω.bins ⟨j.1 / m, hlt⟩ ≤ ∑ a : Fin ν, ω.bins a :=
          Finset.single_le_sum (fun a _ => ω.hbins a) (Finset.mem_univ _)
        linarith
      · have hsum0 : 0 ≤ ∑ a : Fin ν, ω.bins a := Finset.sum_nonneg (fun a _ => ω.hbins a)
        linarith
    have hcomb : (ω.binAt (j.1 / m) + ω.atomL + ω.atomR) * (U * (q : ℝ)) / (ℓ : ℝ) ≤
        ω.mass * (U * (q : ℝ)) / (ℓ : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le hU_q) hℓpos.le
    have hrewrite : ω.binAt (j.1 / m) * (U * (q : ℝ)) / (ℓ : ℝ) +
        ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) + ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) =
        (ω.binAt (j.1 / m) + ω.atomL + ω.atomR) * (U * (q : ℝ)) / (ℓ : ℝ) := by ring
    have hrewrite2 : ω.mass * (U * (q : ℝ)) / (ℓ : ℝ) = ω.mass * U * (q : ℝ) / (ℓ : ℝ) := by ring
    linarith
  exact Nat.ceil_le.mpr (by linarith)

lemma sum_partnerTarget {ν : ℕ} (hν : 2 ≤ ν) (ω : HeightProfile ν) (m ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (U : ℝ) (q : ℕ) :
    ∑ j : Fin (ν * m), partnerTarget ω m ℓ U q j = ω.mass * (U * (q : ℝ)) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold partnerTarget
  simp_rw [Finset.sum_add_distrib]
  -- Term 1: bins sum
  have h1 : ∑ j : Fin (ν * m), ω.binAt (j.1 / m) * (U * (q : ℝ)) / (m : ℝ) =
      (∑ a : Fin ν, ω.bins a) * (U * (q : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ω.binAt (k / m) * (U * (q : ℝ)) / (m : ℝ)) (ν * m)]
    have hsplit : ∑ k ∈ Finset.range (ν * m), ω.binAt (k / m) * (U * (q : ℝ)) / (m : ℝ) =
        ∑ a ∈ Finset.range ν, ∑ u ∈ Finset.range m,
          ω.binAt ((a * m + u) / m) * (U * (q : ℝ)) / (m : ℝ) := by
      have hbi : Finset.range (ν * m) =
          (Finset.range ν).biUnion (fun a => (Finset.range m).image (fun u => a * m + u)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro hk
          refine ⟨k / m, Nat.div_lt_of_lt_mul (by linarith), k % m, Nat.mod_lt k hm_pos, ?_⟩
          rw [mul_comm, Nat.div_add_mod]
        · rintro ⟨a, ha, u, hu, rfl⟩
          have : (a + 1) * m ≤ ν * m := Nat.mul_le_mul_right m ha
          nlinarith
      rw [hbi, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_image]
        intro u1 _ u2 _ heq; dsimp at heq; omega
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_image, Finset.mem_range] at hk1 hk2
        obtain ⟨u1, hu1, rfl⟩ := hk1
        obtain ⟨u2, hu2, heq⟩ := hk2
        have hdiv1 : (a1 * m + u1) / m = a1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hu1, zero_add]
        have hdiv2 : (a2 * m + u2) / m = a2 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hu2, zero_add]
        rw [heq] at hdiv2
        exact hne (hdiv1.symm.trans hdiv2)
    rw [hsplit]
    have hinner : ∀ a ∈ Finset.range ν,
        ∑ u ∈ Finset.range m, ω.binAt ((a * m + u) / m) * (U * (q : ℝ)) / (m : ℝ) =
          ω.binAt a * (U * (q : ℝ)) := by
      intro a _
      have heq : ∀ u ∈ Finset.range m,
          ω.binAt ((a * m + u) / m) * (U * (q : ℝ)) / (m : ℝ) =
            ω.binAt a * (U * (q : ℝ)) / (m : ℝ) := by
        intro u hu
        rw [Finset.mem_range] at hu
        have hdiv : (a * m + u) / m = a := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hu, zero_add]
        rw [hdiv]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hm_r]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun a => ω.binAt a) ν]
    apply Finset.sum_congr rfl
    intro a _
    exact ω.binAt_of_lt a.2
  -- Term 2: left atom sum
  have h2 : ∑ j : Fin (ν * m), (if j.1 < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) =
      ω.atomL * (U * (q : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.range (ν * m)).filter (fun k => k < ℓ) = Finset.range ℓ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have hℓn : ℓ ≤ ν * m := by nlinarith
      omega
    rw [hfilt, Finset.card_range]
    field_simp [hℓ_r]
  -- Term 3: right atom sum
  have h3 : ∑ j : Fin (ν * m), (if ν * m - ℓ ≤ j.1 then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) =
      ω.atomR * (U * (q : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if ν * m - ℓ ≤ k then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.range (ν * m)).filter (fun k => ν * m - ℓ ≤ k) = Finset.Ico (ν * m - ℓ) (ν * m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfilt, Nat.card_Ico]
    have hsub : ν * m - (ν * m - ℓ) = ℓ := by
      have hℓn : ℓ ≤ ν * m := by nlinarith
      omega
    rw [hsub]
    field_simp [hℓ_r]
  rw [h1, h2, h3]
  unfold HeightProfile.mass
  ring

lemma sum_partnerKappa_le {ν : ℕ} (hν : 2 ≤ ν) (ω : HeightProfile ν) (m ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) {U : ℝ} (hU : 0 ≤ U) (q : ℕ) :
    (∑ j : Fin (ν * m), (partnerKappa ω m ℓ U q j : ℝ)) ≤
      ω.mass * (U * (q : ℝ)) + ((ν * m : ℕ) : ℝ) := by
  have hle : ∀ j : Fin (ν * m),
      (partnerKappa ω m ℓ U q j : ℝ) ≤ partnerTarget ω m ℓ U q j + 1 := by
    intro j
    have hlt := Nat.ceil_lt_add_one (partnerTarget_nonneg ω m ℓ hU q j)
    exact le_of_lt hlt
  calc ∑ j : Fin (ν * m), (partnerKappa ω m ℓ U q j : ℝ)
      ≤ ∑ j : Fin (ν * m), (partnerTarget ω m ℓ U q j + 1) :=
        Finset.sum_le_sum (fun j _ => hle j)
    _ = (∑ j : Fin (ν * m), partnerTarget ω m ℓ U q j) + ((ν * m : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = ω.mass * (U * (q : ℝ)) + ((ν * m : ℕ) : ℝ) := by
        rw [sum_partnerTarget hν ω m ℓ hℓ1 hℓm U q]

/-- Regular distance predicate: `1 ≤ d ≤ ν * m - ℓ` and `d % m < m - ℓ`. -/
def IsRegular (ν m ℓ d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ ν * m - ℓ ∧ d % m < m - ℓ

instance (ν m ℓ d : ℕ) : Decidable (IsRegular ν m ℓ d) := by
  unfold IsRegular; infer_instance

/-- At most `2 * ν * ℓ` heights `d ∈ range (ν * m)` fail `IsRegular ν m ℓ d`. -/
lemma card_nonRegular_le (ν m ℓ : ℕ) (hν : 2 ≤ ν) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    ((Finset.range (ν * m)).filter (fun d => ¬ IsRegular ν m ℓ d)).card ≤ 2 * ν * ℓ := by
  classical
  have hm_pos : 0 < m := by omega
  let A1 : Finset ℕ := {0}
  let A2 : Finset ℕ := Finset.Ico (ν * m - ℓ + 1) (ν * m)
  let A3 : Finset ℕ := (Finset.range ν).biUnion (fun a => (Finset.Ico (m - ℓ) m).image (fun r => a * m + r))
  have hsub : (Finset.range (ν * m)).filter (fun d => ¬ IsRegular ν m ℓ d) ⊆ A1 ∪ (A2 ∪ A3) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range, IsRegular, not_and_or, not_le, not_lt] at hd
    rcases hd with ⟨hd_lt, h0 | hhi | hmod⟩
    · have : d = 0 := by omega
      subst this
      exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hd_lt⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      simp only [A3, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
      refine ⟨d / m, Nat.div_lt_of_lt_mul (by linarith), d % m, ⟨hmod, Nat.mod_lt d hm_pos⟩, ?_⟩
      rw [mul_comm, Nat.div_add_mod]
  have hc1 : A1.card = 1 := Finset.card_singleton 0
  have hc2 : A2.card ≤ ℓ := by
    rw [Nat.card_Ico]; omega
  have hc3 : A3.card ≤ ν * ℓ := by
    calc A3.card ≤ ∑ a ∈ Finset.range ν, ((Finset.Ico (m - ℓ) m).image (fun r => a * m + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Finset.range ν, (Finset.Ico (m - ℓ) m).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ν * ℓ := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.card_Ico]
          have : m - (m - ℓ) = ℓ := by omega
          rw [this]
  have hcard_le : ((Finset.range (ν * m)).filter (fun d => ¬ IsRegular ν m ℓ d)).card ≤ 1 + ℓ + ν * ℓ := by
    calc ((Finset.range (ν * m)).filter (fun d => ¬ IsRegular ν m ℓ d)).card
        ≤ (A1 ∪ (A2 ∪ A3)).card := Finset.card_le_card hsub
      _ ≤ A1.card + (A2 ∪ A3).card := Finset.card_union_le _ _
      _ ≤ A1.card + (A2.card + A3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 1 + (ℓ + ν * ℓ) := by omega
      _ = 1 + ℓ + ν * ℓ := by omega
  have h1ℓ : 1 + ℓ ≤ ν * ℓ := by nlinarith
  calc ((Finset.range (ν * m)).filter (fun d => ¬ IsRegular ν m ℓ d)).card
      ≤ 1 + ℓ + ν * ℓ := hcard_le
    _ ≤ ν * ℓ + ν * ℓ := Nat.add_le_add_right h1ℓ _
    _ = 2 * ν * ℓ := by ring

/-- Forward shifted target set at partner height `y` for target `(d, g)`:
elements `z ∈ G` such that `(y - d, z - g) ∈ S`. -/
def targetPlus {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (S : Finset (ℕ × G)) (d : ℕ) (g : G) (y : Fin n) : Finset G :=
  if d ≤ y.1 then (heightFibre S (y.1 - d)).image (· + g) else ∅

/-- Backward shifted target set at partner height `y` for target `(d, g)`:
elements `z ∈ G` such that `(y + d, z + g) ∈ S`. -/
def targetMinus {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (S : Finset (ℕ × G)) (d : ℕ) (g : G) (y : Fin n) : Finset G :=
  if y.1 + d < n then (heightFibre S (y.1 + d)).image (· - g) else ∅

lemma card_targetPlus {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (S : Finset (ℕ × G)) (d : ℕ) (g : G) (y : Fin n) :
    (targetPlus S d g y).card = if d ≤ y.1 then (heightFibre S (y.1 - d)).card else 0 := by
  unfold targetPlus
  split_ifs
  · exact Finset.card_image_of_injective _ (add_left_injective g)
  · rfl

lemma card_targetMinus {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (S : Finset (ℕ × G)) (d : ℕ) (g : G) (y : Fin n) :
    (targetMinus S d g y).card = if y.1 + d < n then (heightFibre S (y.1 + d)).card else 0 := by
  unfold targetMinus
  split_ifs
  · exact Finset.card_image_of_injective _ (sub_left_injective)
  · rfl

/-- Exact bulk convolution helper: for `d = i * m + r` (`i < ν`, `r < m`),
`∑_{s < n - d} f(s / m) * g((s + d) / m) = (m - r) * ∑_a f(a) g(a + i) + r * ∑_a f(a) g(a + i + 1)`
whenever `g(k) = 0` for `k ≥ ν`. -/
lemma sum_bulk_bins (ν m d : ℕ) (_hν : 0 < ν) (hm : 0 < m) (hd_lt : d < ν * m)
    (f g : ℕ → ℝ) (hg_zero : ∀ k, ν ≤ k → g k = 0) :
    ∑ s ∈ Finset.range (ν * m - d), f (s / m) * g ((s + d) / m) =
      ((m - d % m : ℕ) : ℝ) * (∑ a : Fin ν, f a.1 * g (a.1 + d / m)) +
      ((d % m : ℕ) : ℝ) * (∑ a : Fin ν, f a.1 * g (a.1 + d / m + 1)) := by
  let i := d / m
  let r := d % m
  have hr : r < m := Nat.mod_lt d hm
  have hd_eq : d = i * m + r := by
    dsimp [i, r]; rw [mul_comm, Nat.div_add_mod]
  -- Extend the sum from `range (ν * m - d)` to `range (ν * m)` using `g ((s + d) / m) = 0` for `s + d ≥ ν * m`
  have hext : ∑ s ∈ Finset.range (ν * m - d), f (s / m) * g ((s + d) / m) =
      ∑ s ∈ Finset.range (ν * m), f (s / m) * g ((s + d) / m) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
    intro s hs hnot
    simp only [Finset.mem_range] at hs hnot
    have hge : ν * m ≤ s + d := by omega
    have hdiv : ν ≤ (s + d) / m := by
      exact (Nat.le_div_iff_mul_le hm).mpr hge
    rw [hg_zero _ hdiv, mul_zero]
  rw [hext]
  -- Split `range (ν * m)` into `a ∈ range ν`, `u ∈ range m`, `s = a * m + u`
  have hbi : Finset.range (ν * m) =
      (Finset.range ν).biUnion (fun a => (Finset.range m).image (fun u => a * m + u)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hk
      refine ⟨k / m, Nat.div_lt_of_lt_mul (by linarith), k % m, Nat.mod_lt k hm, ?_⟩
      rw [mul_comm, Nat.div_add_mod]
    · rintro ⟨a, ha, u, hu, rfl⟩
      have : (a + 1) * m ≤ ν * m := Nat.mul_le_mul_right m ha
      nlinarith
  rw [hbi, Finset.sum_biUnion]
  · have hinner : ∀ a ∈ Finset.range ν,
        ∑ s ∈ (Finset.range m).image (fun u => a * m + u), f (s / m) * g ((s + d) / m) =
          ((m - r : ℕ) : ℝ) * (f a * g (a + i)) + ((r : ℕ) : ℝ) * (f a * g (a + i + 1)) := by
      intro a _
      rw [Finset.sum_image (fun u1 _ u2 _ h => by omega)]
      -- Split `range m = range (m - r) ∪ Ico (m - r) m`
      have hrange_split : Finset.range m = Finset.range (m - r) ∪ Finset.Ico (m - r) m := by
        ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (m - r)) (Finset.Ico (m - r) m) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega
      rw [hrange_split, Finset.sum_union hdisj]
      have hlow : ∑ u ∈ Finset.range (m - r), f ((a * m + u) / m) * g ((a * m + u + d) / m) =
          ((m - r : ℕ) : ℝ) * (f a * g (a + i)) := by
        have hcongr : ∀ u ∈ Finset.range (m - r),
            f ((a * m + u) / m) * g ((a * m + u + d) / m) = f a * g (a + i) := by
          intro u hu
          rw [Finset.mem_range] at hu
          have h1 : (a * m + u) / m = a := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
          have h2 : (a * m + u + d) / m = a + i := by
            have heq : a * m + u + d = (u + r) + (a + i) * m := by rw [hd_eq]; ring
            rw [heq, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
          rw [h1, h2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hhigh : ∑ u ∈ Finset.Ico (m - r) m, f ((a * m + u) / m) * g ((a * m + u + d) / m) =
          ((r : ℕ) : ℝ) * (f a * g (a + i + 1)) := by
        have hcongr : ∀ u ∈ Finset.Ico (m - r) m,
            f ((a * m + u) / m) * g ((a * m + u + d) / m) = f a * g (a + i + 1) := by
          intro u hu
          rw [Finset.mem_Ico] at hu
          have h1 : (a * m + u) / m = a := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu.2, zero_add]
          have h2 : (a * m + u + d) / m = a + i + 1 := by
            have heq : a * m + u + d = (u + r - m) + (a + i + 1) * m := by
              rw [hd_eq]; zify [show m ≤ u + r by omega]; ring
            rw [heq, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
          rw [h1, h2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hsub : m - (m - r) = r := by omega
        rw [hsub]
      rw [hlow, hhigh]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun a => f a * g (a + i)) ν,
        Fin.sum_univ_eq_sum_range (fun a => f a * g (a + i + 1)) ν]
  · intro a1 _ a2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_range] at hk1 hk2
    obtain ⟨u1, hu1, rfl⟩ := hk1
    obtain ⟨u2, hu2, heq⟩ := hk2
    have hdiv1 : (a1 * m + u1) / m = a1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu1, zero_add]
    have hdiv2 : (a2 * m + u2) / m = a2 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu2, zero_add]
    rw [heq] at hdiv2
    exact hne (hdiv1.symm.trans hdiv2)

/-- Forward mean lower bound: for every regular `d` and `g : G`,
`∑ y, (κ y / |G|) * |targetPlus S d g y| ≥ (1 + ε) * q`. -/
lemma mean_plus_ge
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 0 < Fintype.card G)
    {ν : ℕ} (hν : 2 ≤ ν) (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (S : Finset (ℕ × G)) (β ω : HeightProfile ν)
    (hDom : Dominates S β m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))))
    (q : ℕ) (ε : ℝ) (hCPlus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CPlus β ω i e)
    (d : ℕ) (hd_lt : d < ν * m) (hd_reg : IsRegular ν m ℓ d) (g : G) :
    (1 + ε) * (q : ℝ) ≤
      ∑ y : Fin (ν * m),
        ((partnerKappa ω m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))) q y : ℝ) /
          (Fintype.card G : ℝ)) * ((targetPlus S d g y).card : ℝ) := by
  let n := ν * m
  let U := Real.sqrt ((n : ℝ) * (Fintype.card G : ℝ))
  have hm_pos : 0 < m := by omega
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hU_sq : U * U = (ν : ℝ) * (m : ℝ) * (Fintype.card G : ℝ) := by
    dsimp [U, n]
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := hG_pos.ne'
  let i_nat := d / m
  let r := d % m
  have hi_lt : i_nat < ν := Nat.div_lt_of_lt_mul (by linarith)
  have hi_comp : ν - 1 - i_nat < ν := by
    have h1 : 0 < ν := by omega
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt h1 Nat.zero_lt_one)
  have hℓ_le_n : ℓ ≤ n := by dsimp [n]; nlinarith
  let i : Fin ν := ⟨i_nat, hi_lt⟩
  have hr_lt : r < m - ℓ := hd_reg.2.2
  have hd_le : d ≤ n - ℓ := hd_reg.2.1
  have hd_eq : d = i_nat * m + r := by
    dsimp [i_nat, r]; rw [mul_comm, Nat.div_add_mod]
  -- Step 1: Lower bound `κ y` by `partnerTarget y` and reindex `y = s + d` over `s ∈ range (n - d)`
  have hstep1 :
      (1 / (Fintype.card G : ℝ)) *
        (∑ s ∈ Finset.range (n - d),
          (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
            (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
          ((heightFibre S s).card : ℝ)) ≤
      ∑ y : Fin n, ((partnerKappa ω m ℓ U q y : ℝ) / (Fintype.card G : ℝ)) * ((targetPlus S d g y).card : ℝ) := by
    have hrhs_eq :
        ∑ y : Fin n, ((partnerKappa ω m ℓ U q y : ℝ) / (Fintype.card G : ℝ)) * ((targetPlus S d g y).card : ℝ) =
        ∑ k ∈ Finset.range n,
          (if hk : k < n then
            ((partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) / (Fintype.card G : ℝ)) *
              ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
      rw [← Fin.sum_univ_eq_sum_range _ n]
      apply Finset.sum_congr rfl
      intro y _; rw [dif_pos y.2]
    rw [hrhs_eq]
    have hreind : ∑ s ∈ Finset.range (n - d),
        (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
          (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
        ((heightFibre S s).card : ℝ) ≤
      ∑ k ∈ Finset.range n,
        (if hk : k < n then
          (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
        else 0) := by
      -- Map `s ∈ range (n - d)` to `k = s + d ∈ Ico d n ⊆ range n`
      have hsub : (Finset.range (n - d)).image (· + d) ⊆ Finset.range n := by
        intro k hk
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_range] at hs ⊢; omega
      have hnonneg : ∀ k ∈ Finset.range n,
          0 ≤ (if hk : k < n then
            (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
        intro k _; split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
      calc ∑ s ∈ Finset.range (n - d),
            (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
              (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
            ((heightFibre S s).card : ℝ)
          ≤ ∑ s ∈ Finset.range (n - d),
            (if hk : s + d < n then
              (partnerKappa ω m ℓ U q ⟨s + d, hk⟩ : ℝ) * ((targetPlus S d g ⟨s + d, hk⟩).card : ℝ)
            else 0) := by
            apply Finset.sum_le_sum
            intro s hs
            rw [Finset.mem_range] at hs
            have hk : s + d < n := by omega
            rw [dif_pos hk, card_targetPlus, if_pos (by omega : d ≤ s + d), Nat.add_sub_cancel]
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have hle1 := partnerTarget_le_partnerKappa ω m ℓ U q ⟨s + d, hk⟩
            unfold partnerTarget at hle1
            have hleft_nn : 0 ≤ (if s + d < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) := by
              split_ifs
              · exact div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
              · exact le_rfl
            linarith
        _ = ∑ k ∈ (Finset.range (n - d)).image (· + d),
            (if hk : k < n then
              (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
            else 0) := by
            rw [Finset.sum_image (fun s1 _ s2 _ h => by omega)]
        _ ≤ ∑ k ∈ Finset.range n,
            (if hk : k < n then
              (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
            else 0) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
    have hdiv_eq : ∑ k ∈ Finset.range n,
        (if hk : k < n then
          ((partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) / (Fintype.card G : ℝ)) *
            ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
        else 0) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ k ∈ Finset.range n,
          (if hk : k < n then
            (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetPlus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left hreind (by positivity)
  -- Step 2: Split sum into `base` part and `rightAdd` part
  have hsplit : ∑ s ∈ Finset.range (n - d),
      (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
        (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
      ((heightFibre S s).card : ℝ) =
    (∑ s ∈ Finset.range (n - d),
      ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * ((heightFibre S s).card : ℝ)) +
    (∑ s ∈ Finset.range (n - d),
      (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S s).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; ring
  -- Step 2a: Lower bound `rightAdd` part
  have hRight : (ν : ℝ) * (ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ s ∈ Finset.range (n - d),
        (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S s).card : ℝ) := by
    have hsub : Finset.Ico (n - ℓ - d) (n - d) ⊆ Finset.range (n - d) := by
      intro s hs; rw [Finset.mem_Ico] at hs; exact Finset.mem_range.mpr hs.2
    have hterm_ge : ∀ s ∈ Finset.Ico (n - ℓ - d) (n - d),
        (ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins ⟨ν - 1 - i_nat, by omega⟩ * U / (m : ℝ)) ≤
          (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S s).card : ℝ) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [if_pos (by omega : n - ℓ ≤ s + d)]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ))
      have hs_lo : (ν - 1 - i_nat) * m ≤ s := by
        have h1 : (ν - 1 - i_nat) * m + m = (ν - i_nat) * m := by
          have : (ν - 1 - i_nat) + 1 = ν - i_nat := by omega
          calc (ν - 1 - i_nat) * m + m = ((ν - 1 - i_nat) + 1) * m := by ring
            _ = (ν - i_nat) * m := by rw [this]
        have h2 : n = (ν - i_nat) * m + i_nat * m := by
          have : (ν - i_nat) + i_nat = ν := by omega
          calc n = ν * m := rfl
            _ = ((ν - i_nat) + i_nat) * m := by rw [this]
            _ = (ν - i_nat) * m + i_nat * m := by ring
        omega
      have hs_hi : s < ((ν - 1 - i_nat) + 1) * m := by
        have h1 : ((ν - 1 - i_nat) + 1) * m = (ν - i_nat) * m := by
          have : (ν - 1 - i_nat) + 1 = ν - i_nat := by omega
          rw [this]
        have h2 : n = (ν - i_nat) * m + i_nat * m := by
          have : (ν - i_nat) + i_nat = ν := by omega
          calc n = ν * m := rfl
            _ = ((ν - i_nat) + i_nat) * m := by rw [this]
            _ = (ν - i_nat) * m + i_nat * m := by ring
        omega
      exact hDom.1 ⟨ν - 1 - i_nat, by omega⟩ s hs_lo hs_hi
    calc (ν : ℝ) * (ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ)
        = (ℓ : ℝ) * ((ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins ⟨ν - 1 - i_nat, by omega⟩ * U / (m : ℝ))) := by
          have hcalc : (ℓ : ℝ) * ((ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins ⟨ν - 1 - i_nat, by omega⟩ * U / (m : ℝ))) =
              ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * U) * (q : ℝ) / (m : ℝ) := by
            field_simp [hℓ_r, hm_r]
          rw [hcalc, hU_sq]
          field_simp [hm_r]
      _ = ∑ _s ∈ Finset.Ico (n - ℓ - d) (n - d),
            (ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins ⟨ν - 1 - i_nat, by omega⟩ * U / (m : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hlen : n - d - (n - ℓ - d) = ℓ := by omega
          rw [hlen]
      _ ≤ ∑ s ∈ Finset.Ico (n - ℓ - d) (n - d),
            (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S s).card : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ s ∈ Finset.range (n - d),
            (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S s).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro s _ _
          split_ifs
          · exact mul_nonneg (div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)) (Nat.cast_nonneg _)
          · simp
  -- Step 2b: Lower bound `base` part by separating left-atom excess (`s < ℓ`) and bulk floor
  have hBase_decomp :
      (∑ s ∈ Finset.range (n - d),
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt (s / m) * U / (m : ℝ))) +
      (∑ s ∈ Finset.range ℓ,
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ))) ≤
      ∑ s ∈ Finset.range (n - d),
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * ((heightFibre S s).card : ℝ) := by
    have hℓ_sub : Finset.range ℓ ⊆ Finset.range (n - d) := Finset.range_mono (by omega)
    have hrw : ∑ s ∈ Finset.range ℓ,
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) =
      ∑ s ∈ Finset.range (n - d),
        (if s < ℓ then ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hrw, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mem_range] at hs
    have hw_nn : 0 ≤ ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) :=
      div_nonneg (mul_nonneg (ω.binAt_nonneg _) (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg m)
    split_ifs with hsℓ
    · have hs0 : s / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [hs0]; linarith
    · rw [add_zero]
      apply mul_le_mul_of_nonneg_left _ hw_nn
      have ha_lt : s / m < ν := Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [n] at *; omega)
      rw [β.binAt_of_lt ha_lt]
      have hlo : (s / m) * m ≤ s := Nat.div_mul_le_self s m
      have hhi : s < (s / m + 1) * m := by
        have := Nat.lt_div_mul_add hm_pos (a := s)
        linarith
      exact hDom.1 ⟨s / m, ha_lt⟩ s hlo hhi
  -- Left atom part
  have hLeft : (ν : ℝ) * (β.atomL * ω.bins i) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ s ∈ Finset.range ℓ,
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) := by
    have hcongr : ∀ s ∈ Finset.range ℓ,
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) =
        (ω.bins i * (U * (q : ℝ)) / (m : ℝ)) * (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hdiv : (s + d) / m = i_nat := by
        have heq : s + d = (s + r) + i_nat * m := by rw [hd_eq]; ring
        rw [heq, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv, ω.binAt_of_lt hi_lt]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hw_nn : 0 ≤ ω.bins i * (U * (q : ℝ)) / (m : ℝ) :=
      div_nonneg (mul_nonneg (ω.hbins i) (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg m)
    calc (ν : ℝ) * (β.atomL * ω.bins i) * (Fintype.card G : ℝ) * (q : ℝ)
        = (ω.bins i * (U * (q : ℝ)) / (m : ℝ)) * (β.atomL * U) := by
          have hcalc : (ω.bins i * (U * (q : ℝ)) / (m : ℝ)) * (β.atomL * U) =
              β.atomL * ω.bins i * (U * U) * (q : ℝ) / (m : ℝ) := by ring
          rw [hcalc, hU_sq]
          field_simp [hm_r]
      _ ≤ (ω.bins i * (U * (q : ℝ)) / (m : ℝ)) *
            ∑ s ∈ Finset.range ℓ, (((heightFibre S s).card : ℝ) - β.binAt 0 * U / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hDom.2.1 hw_nn
  -- Bulk floor part via `sum_bulk_bins`
  have hBulk :
      ∑ s ∈ Finset.range (n - d),
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt (s / m) * U / (m : ℝ)) =
      (((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 0))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 1))) *
        (Fintype.card G : ℝ) * (q : ℝ) := by
    have hfac : ∑ s ∈ Finset.range (n - d),
        ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt (s / m) * U / (m : ℝ)) =
      ((U * U * (q : ℝ)) / ((m : ℝ) * (m : ℝ))) *
        ∑ s ∈ Finset.range (n - d), β.binAt (s / m) * ω.binAt ((s + d) / m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hfac, sum_bulk_bins ν m d (by omega) hm_pos hd_lt β.binAt ω.binAt (fun k hk => by simp [HeightProfile.binAt, show ¬ k < ν by omega])]
    have hsum0 : ∑ a : Fin ν, β.binAt a.1 * ω.binAt (a.1 + d / m) =
        ∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 0) := by
      apply Finset.sum_congr rfl; intro a _; rw [β.binAt_of_lt a.2, add_zero]
    have hsum1 : ∑ a : Fin ν, β.binAt a.1 * ω.binAt (a.1 + d / m + 1) =
        ∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 1) := by
      apply Finset.sum_congr rfl; intro a _; rw [β.binAt_of_lt a.2]
    rw [hsum0, hsum1, hU_sq]
    change (((ν : ℝ) * (m : ℝ) * (Fintype.card G : ℝ) * (q : ℝ)) / ((m : ℝ) * (m : ℝ))) *
      (((m - r : ℕ) : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 0)) +
       ((r : ℕ) : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 1))) = _
    field_simp [hm_r]
  -- Step 3: Combine into convex combination of `CPlus β ω i 0` and `CPlus β ω i 1`!
  have hconv_w : (((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ)) = 1 := by
    have hmr : ((m - r : ℕ) : ℝ) + ((r : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : r ≤ m)
    rw [← add_div, hmr, div_self hm_r]
  have hC0 : 1 + ε ≤ CPlus β ω i 0 := hCPlus i 0
  have hC1 : 1 + ε ≤ CPlus β ω i 1 := hCPlus i 1
  have hC_comb : (1 + ε) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ((((m - r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 0 +
       (((r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 1) * (Fintype.card G : ℝ) * (q : ℝ) := by
    have h1 : 1 + ε ≤ (((m - r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 0 +
        (((r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 1 := by
      have hw0 : 0 ≤ ((m - r : ℕ) : ℝ) / (m : ℝ) := by positivity
      have hw1 : 0 ≤ ((r : ℕ) : ℝ) / (m : ℝ) := by positivity
      have ha : (((m - r : ℕ) : ℝ) / (m : ℝ)) * (1 + ε) ≤ (((m - r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 0 :=
        mul_le_mul_of_nonneg_left hC0 hw0
      have hb : (((r : ℕ) : ℝ) / (m : ℝ)) * (1 + ε) ≤ (((r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 1 :=
        mul_le_mul_of_nonneg_left hC1 hw1
      calc 1 + ε = ((((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ))) * (1 + ε) := by rw [hconv_w, one_mul]
        _ ≤ _ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hG_pos.le) (Nat.cast_nonneg q)
  have hC_expand :
      ((((m - r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 0 +
       (((r : ℕ) : ℝ) / (m : ℝ)) * CPlus β ω i 1) * (Fintype.card G : ℝ) * (q : ℝ) =
      (((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 0))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 1))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (ν : ℝ) * (β.atomL * ω.bins i) * (Fintype.card G : ℝ) * (q : ℝ) +
      (ν : ℝ) * (ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ) := by
    unfold CPlus
    change ((((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * ((∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 0)) +
        β.atomL * ω.bins i + ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩)) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * ((∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + 1)) +
        β.atomL * ω.bins i + ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩))) * (Fintype.card G : ℝ) * (q : ℝ) = _
    have hlin : ((((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ))) = 1 := hconv_w
    linear_combination
      ((ν : ℝ) * (β.atomL * ω.bins i + ω.atomR * β.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ)) * hlin
  have htotal_num : (1 + ε) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ s ∈ Finset.range (n - d),
        (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
          (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
        ((heightFibre S s).card : ℝ) := by
    rw [hsplit]
    linarith [hC_comb, hC_expand, hBulk, hLeft, hRight, hBase_decomp]
  have hdiv_final : (1 + ε) * (q : ℝ) ≤
      (1 / (Fintype.card G : ℝ)) *
        ∑ s ∈ Finset.range (n - d),
          (ω.binAt ((s + d) / m) * (U * (q : ℝ)) / (m : ℝ) +
            (if n - ℓ ≤ s + d then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
          ((heightFibre S s).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htotal_num (show (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ) by positivity)
    have hcancel : (1 / (Fintype.card G : ℝ)) * ((1 + ε) * (Fintype.card G : ℝ) * (q : ℝ)) = (1 + ε) * (q : ℝ) := by
      calc (1 / (Fintype.card G : ℝ)) * ((1 + ε) * (Fintype.card G : ℝ) * (q : ℝ))
          = ((1 / (Fintype.card G : ℝ)) * (Fintype.card G : ℝ)) * ((1 + ε) * (q : ℝ)) := by ring
        _ = 1 * ((1 + ε) * (q : ℝ)) := by rw [one_div_mul_cancel hG_ne]
        _ = (1 + ε) * (q : ℝ) := one_mul _
    rw [hcancel] at hmul; exact hmul
  exact hdiv_final.trans hstep1

set_option maxHeartbeats 600000 in
/-- Backward mean lower bound: for every regular `d` and `g : G`,
`∑ y, (κ y / |G|) * |targetMinus S d g y| ≥ (1 + ε) * q`. -/
lemma mean_minus_ge
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 0 < Fintype.card G)
    {ν : ℕ} (hν : 2 ≤ ν) (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (S : Finset (ℕ × G)) (β ω : HeightProfile ν)
    (hDom : Dominates S β m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))))
    (q : ℕ) (ε : ℝ) (hCMinus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CMinus β ω i e)
    (d : ℕ) (hd_lt : d < ν * m) (hd_reg : IsRegular ν m ℓ d) (g : G) :
    (1 + ε) * (q : ℝ) ≤
      ∑ y : Fin (ν * m),
        ((partnerKappa ω m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))) q y : ℝ) /
          (Fintype.card G : ℝ)) * ((targetMinus S d g y).card : ℝ) := by
  let n := ν * m
  let U := Real.sqrt ((n : ℝ) * (Fintype.card G : ℝ))
  have hm_pos : 0 < m := by omega
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hU_sq : U * U = (ν : ℝ) * (m : ℝ) * (Fintype.card G : ℝ) := by
    dsimp [U, n]
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := hG_pos.ne'
  let i_nat := d / m
  let r := d % m
  have hi_lt : i_nat < ν := Nat.div_lt_of_lt_mul (by linarith)
  have hi_comp : ν - 1 - i_nat < ν := by
    have h1 : 0 < ν := by omega
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt h1 Nat.zero_lt_one)
  have hℓ_le_n : ℓ ≤ n := by dsimp [n]; nlinarith
  let i : Fin ν := ⟨i_nat, hi_lt⟩
  have hr_lt : r < m - ℓ := hd_reg.2.2
  have hd_le : d ≤ n - ℓ := hd_reg.2.1
  have hd_eq : d = i_nat * m + r := by
    dsimp [i_nat, r]; rw [mul_comm, Nat.div_add_mod]
  -- Step 1: Lower bound by sum over `y ∈ range (n - d)`
  have hstep1 :
      (1 / (Fintype.card G : ℝ)) *
        (∑ y ∈ Finset.range (n - d),
          (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
            (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
          ((heightFibre S (y + d)).card : ℝ)) ≤
      ∑ y : Fin n, ((partnerKappa ω m ℓ U q y : ℝ) / (Fintype.card G : ℝ)) * ((targetMinus S d g y).card : ℝ) := by
    have hrhs_eq :
        ∑ y : Fin n, ((partnerKappa ω m ℓ U q y : ℝ) / (Fintype.card G : ℝ)) * ((targetMinus S d g y).card : ℝ) =
        ∑ k ∈ Finset.range n,
          (if hk : k < n then
            ((partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) / (Fintype.card G : ℝ)) *
              ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
      rw [← Fin.sum_univ_eq_sum_range _ n]
      apply Finset.sum_congr rfl
      intro y _; rw [dif_pos y.2]
    rw [hrhs_eq]
    have hreind : ∑ y ∈ Finset.range (n - d),
        (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
          (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
        ((heightFibre S (y + d)).card : ℝ) ≤
      ∑ k ∈ Finset.range n,
        (if hk : k < n then
          (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
        else 0) := by
      have hsub : Finset.range (n - d) ⊆ Finset.range n := Finset.range_mono (Nat.sub_le _ _)
      have hnonneg : ∀ k ∈ Finset.range n,
          0 ≤ (if hk : k < n then
            (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
        intro k _; split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
      calc ∑ y ∈ Finset.range (n - d),
            (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
              (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
            ((heightFibre S (y + d)).card : ℝ)
          ≤ ∑ y ∈ Finset.range (n - d),
            (if hk : y < n then
              (partnerKappa ω m ℓ U q ⟨y, hk⟩ : ℝ) * ((targetMinus S d g ⟨y, hk⟩).card : ℝ)
            else 0) := by
            apply Finset.sum_le_sum
            intro y hy
            rw [Finset.mem_range] at hy
            have hk : y < n := by omega
            rw [dif_pos hk, card_targetMinus, if_pos (by omega : y + d < n)]
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have hle1 := partnerTarget_le_partnerKappa ω m ℓ U q ⟨y, hk⟩
            unfold partnerTarget at hle1
            have hright_nn : 0 ≤ (if n - ℓ ≤ y then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0) := by
              split_ifs
              · exact div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
              · exact le_rfl
            linarith
        _ ≤ ∑ k ∈ Finset.range n,
            (if hk : k < n then
              (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
            else 0) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
    have hdiv_eq : ∑ k ∈ Finset.range n,
        (if hk : k < n then
          ((partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) / (Fintype.card G : ℝ)) *
            ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
        else 0) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ k ∈ Finset.range n,
          (if hk : k < n then
            (partnerKappa ω m ℓ U q ⟨k, hk⟩ : ℝ) * ((targetMinus S d g ⟨k, hk⟩).card : ℝ)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left hreind (by positivity)
  -- Step 2: Split into `base` and `leftAdd`
  have hsplit : ∑ y ∈ Finset.range (n - d),
      (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
        (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
      ((heightFibre S (y + d)).card : ℝ) =
    (∑ y ∈ Finset.range (n - d),
      ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * ((heightFibre S (y + d)).card : ℝ)) +
    (∑ y ∈ Finset.range (n - d),
      (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S (y + d)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _; ring
  -- Step 2a: `leftAdd` term on `y ∈ range ℓ`
  have hLeftAdd : (ν : ℝ) * (ω.atomL * β.bins i) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ y ∈ Finset.range (n - d),
        (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S (y + d)).card : ℝ) := by
    have hsub : Finset.range ℓ ⊆ Finset.range (n - d) := Finset.range_mono (by omega)
    have hterm_ge : ∀ y ∈ Finset.range ℓ,
        (ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins i * U / (m : ℝ)) ≤
          (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S (y + d)).card : ℝ) := by
      intro y hy
      rw [Finset.mem_range] at hy
      rw [if_pos hy]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ))
      have hy_lo : i_nat * m ≤ y + d := by omega
      have hy_hi : y + d < (i_nat + 1) * m := by
        have : (i_nat + 1) * m = i_nat * m + m := by ring
        omega
      exact hDom.1 i (y + d) hy_lo hy_hi
    calc (ν : ℝ) * (ω.atomL * β.bins i) * (Fintype.card G : ℝ) * (q : ℝ)
        = (ℓ : ℝ) * ((ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins i * U / (m : ℝ))) := by
          have hcalc : (ℓ : ℝ) * ((ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins i * U / (m : ℝ))) =
              ω.atomL * β.bins i * (U * U) * (q : ℝ) / (m : ℝ) := by
            field_simp [hℓ_r, hm_r]
          rw [hcalc, hU_sq]
          field_simp [hm_r]
      _ = ∑ _y ∈ Finset.range ℓ, (ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ)) * (β.bins i * U / (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Finset.range ℓ,
            (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S (y + d)).card : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ y ∈ Finset.range (n - d),
            (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0) * ((heightFibre S (y + d)).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro y _ _
          split_ifs
          · exact mul_nonneg (div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)) (Nat.cast_nonneg _)
          · simp
  -- Step 2b: Decompose `base` into bulk floor + right-atom excess of `S` on `y ∈ Ico (n - ℓ - d) (n - d)`
  have hBase_decomp :
      (∑ y ∈ Finset.range (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt ((y + d) / m) * U / (m : ℝ))) +
      (∑ y ∈ Finset.Ico (n - ℓ - d) (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ))) ≤
      ∑ y ∈ Finset.range (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * ((heightFibre S (y + d)).card : ℝ) := by
    have hrw : ∑ y ∈ Finset.Ico (n - ℓ - d) (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) =
      ∑ y ∈ Finset.range (n - d),
        (if n - ℓ - d ≤ y then
          ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ))
        else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hrw, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y hy
    rw [Finset.mem_range] at hy
    have hw_nn : 0 ≤ ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) :=
      div_nonneg (mul_nonneg (ω.binAt_nonneg _) (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg m)
    split_ifs with hyR
    · have hyd_div : (y + d) / m = ν - 1 := by
        have hlo : (ν - 1) * m ≤ y + d := by
          have : (ν - 1) * m + m = ν * m := by
            have : (ν - 1) + 1 = ν := by omega
            calc (ν - 1) * m + m = ((ν - 1) + 1) * m := by ring
              _ = ν * m := by rw [this]
          omega
        have hhi : y + d < (ν - 1 + 1) * m := by
          have : ν - 1 + 1 = ν := by omega
          rw [this]; omega
        have hge : ν - 1 ≤ (y + d) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo
        have hlt : (y + d) / m < ν := Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [n] at *; omega)
        omega
      rw [hyd_div]; linarith
    · rw [add_zero]
      apply mul_le_mul_of_nonneg_left _ hw_nn
      have ha_lt : (y + d) / m < ν := Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [n] at *; omega)
      rw [β.binAt_of_lt ha_lt]
      have hlo : ((y + d) / m) * m ≤ y + d := Nat.div_mul_le_self (y + d) m
      have hhi : y + d < ((y + d) / m + 1) * m := by
        have := Nat.lt_div_mul_add hm_pos (a := y + d)
        linarith
      exact hDom.1 ⟨(y + d) / m, ha_lt⟩ (y + d) hlo hhi
  -- Right atom excess of `S`
  have hRightExcess : (ν : ℝ) * (β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ y ∈ Finset.Ico (n - ℓ - d) (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) := by
    have hcongr : ∀ y ∈ Finset.Ico (n - ℓ - d) (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) =
        (ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * (q : ℝ)) / (m : ℝ)) *
          (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      have hy_div : y / m = ν - 1 - i_nat := by
        have h1 : (ν - 1 - i_nat) * m + m = (ν - i_nat) * m := by
          have : (ν - 1 - i_nat) + 1 = ν - i_nat := by omega
          calc (ν - 1 - i_nat) * m + m = ((ν - 1 - i_nat) + 1) * m := by ring
            _ = (ν - i_nat) * m := by rw [this]
        have h2 : n = (ν - i_nat) * m + i_nat * m := by
          have : (ν - i_nat) + i_nat = ν := by omega
          calc n = ν * m := rfl
            _ = ((ν - i_nat) + i_nat) * m := by rw [this]
            _ = (ν - i_nat) * m + i_nat * m := by ring
        have hlo : (ν - 1 - i_nat) * m ≤ y := by omega
        have hhi : y < ((ν - 1 - i_nat) + 1) * m := by
          have : (ν - 1 - i_nat) + 1 = ν - i_nat := by omega
          rw [this]; omega
        have hge : ν - 1 - i_nat ≤ y / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo
        have hlt : y / m < (ν - 1 - i_nat) + 1 := Nat.div_lt_of_lt_mul (by linarith)
        omega
      rw [hy_div, ω.binAt_of_lt (by omega : ν - 1 - i_nat < ν)]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hshift : ∑ y ∈ Finset.Ico (n - ℓ - d) (n - d),
        (((heightFibre S (y + d)).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) =
      ∑ s ∈ Finset.Ico (n - ℓ) n,
        (((heightFibre S s).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) := by
      have himg : (Finset.Ico (n - ℓ - d) (n - d)).image (· + d) = Finset.Ico (n - ℓ) n := by
        ext s
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
        · intro ⟨h1, h2⟩; exact ⟨s - d, ⟨by omega, by omega⟩, by omega⟩
      rw [← himg, Finset.sum_image (fun y1 _ y2 _ h => by omega)]
    rw [hshift]
    have hw_nn : 0 ≤ ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * (q : ℝ)) / (m : ℝ) :=
      div_nonneg (mul_nonneg (ω.hbins _) (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg m)
    calc (ν : ℝ) * (β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ)
        = (ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * (q : ℝ)) / (m : ℝ)) * (β.atomR * U) := by
          have hcalc : (ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * (q : ℝ)) / (m : ℝ)) * (β.atomR * U) =
              β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * U) * (q : ℝ) / (m : ℝ) := by ring
          rw [hcalc, hU_sq]
          field_simp [hm_r]
      _ ≤ (ω.bins ⟨ν - 1 - i_nat, by omega⟩ * (U * (q : ℝ)) / (m : ℝ)) *
            ∑ s ∈ Finset.Ico (n - ℓ) n, (((heightFibre S s).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hDom.2.2 hw_nn
  -- Bulk floor part via `sum_bulk_bins`
  have hBulk :
      ∑ y ∈ Finset.range (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt ((y + d) / m) * U / (m : ℝ)) =
      (((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 0))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 1))) *
        (Fintype.card G : ℝ) * (q : ℝ) := by
    have hfac : ∑ y ∈ Finset.range (n - d),
        ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) * (β.binAt ((y + d) / m) * U / (m : ℝ)) =
      ((U * U * (q : ℝ)) / ((m : ℝ) * (m : ℝ))) *
        ∑ y ∈ Finset.range (n - d), ω.binAt (y / m) * β.binAt ((y + d) / m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hfac, sum_bulk_bins ν m d (by omega) hm_pos hd_lt ω.binAt β.binAt (fun k hk => by simp [HeightProfile.binAt, show ¬ k < ν by omega])]
    have hsum0 : ∑ a : Fin ν, ω.binAt a.1 * β.binAt (a.1 + d / m) =
        ∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 0) := by
      apply Finset.sum_congr rfl; intro a _; rw [ω.binAt_of_lt a.2, add_zero]
    have hsum1 : ∑ a : Fin ν, ω.binAt a.1 * β.binAt (a.1 + d / m + 1) =
        ∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 1) := by
      apply Finset.sum_congr rfl; intro a _; rw [ω.binAt_of_lt a.2]
    rw [hsum0, hsum1, hU_sq]
    change (((ν : ℝ) * (m : ℝ) * (Fintype.card G : ℝ) * (q : ℝ)) / ((m : ℝ) * (m : ℝ))) *
      (((m - r : ℕ) : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 0)) +
       ((r : ℕ) : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 1))) = _
    field_simp [hm_r]
  -- Step 3: Combine into convex combination of `CMinus β ω i 0` and `CMinus β ω i 1`
  have hconv_w : (((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ)) = 1 := by
    have hmr : ((m - r : ℕ) : ℝ) + ((r : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : r ≤ m)
    rw [← add_div, hmr, div_self hm_r]
  have hC0 : 1 + ε ≤ CMinus β ω i 0 := hCMinus i 0
  have hC1 : 1 + ε ≤ CMinus β ω i 1 := hCMinus i 1
  have hC_comb : (1 + ε) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ((((m - r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 0 +
       (((r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 1) * (Fintype.card G : ℝ) * (q : ℝ) := by
    have h1 : 1 + ε ≤ (((m - r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 0 +
        (((r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 1 := by
      have hw0 : 0 ≤ ((m - r : ℕ) : ℝ) / (m : ℝ) := by positivity
      have hw1 : 0 ≤ ((r : ℕ) : ℝ) / (m : ℝ) := by positivity
      have ha : (((m - r : ℕ) : ℝ) / (m : ℝ)) * (1 + ε) ≤ (((m - r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 0 :=
        mul_le_mul_of_nonneg_left hC0 hw0
      have hb : (((r : ℕ) : ℝ) / (m : ℝ)) * (1 + ε) ≤ (((r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 1 :=
        mul_le_mul_of_nonneg_left hC1 hw1
      calc 1 + ε = ((((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ))) * (1 + ε) := by rw [hconv_w, one_mul]
        _ ≤ _ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hG_pos.le) (Nat.cast_nonneg q)
  have hC_expand :
      ((((m - r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 0 +
       (((r : ℕ) : ℝ) / (m : ℝ)) * CMinus β ω i 1) * (Fintype.card G : ℝ) * (q : ℝ) =
      (((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 0))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * (∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 1))) *
        (Fintype.card G : ℝ) * (q : ℝ) +
      (ν : ℝ) * (ω.atomL * β.bins i) * (Fintype.card G : ℝ) * (q : ℝ) +
      (ν : ℝ) * (β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ) := by
    unfold CMinus CPlus
    change ((((m - r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * ((∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 0)) +
        ω.atomL * β.bins i + β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩)) +
      (((r : ℕ) : ℝ) / (m : ℝ)) * ((ν : ℝ) * ((∑ a : Fin ν, ω.bins a * β.binAt (a.1 + i.1 + 1)) +
        ω.atomL * β.bins i + β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩))) * (Fintype.card G : ℝ) * (q : ℝ) = _
    have hlin : ((((m - r : ℕ) : ℝ) / (m : ℝ)) + (((r : ℕ) : ℝ) / (m : ℝ))) = 1 := hconv_w
    linear_combination
      ((ν : ℝ) * (ω.atomL * β.bins i + β.atomR * ω.bins ⟨ν - 1 - i_nat, by omega⟩) * (Fintype.card G : ℝ) * (q : ℝ)) * hlin
  have htotal_num : (1 + ε) * (Fintype.card G : ℝ) * (q : ℝ) ≤
      ∑ y ∈ Finset.range (n - d),
        (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
          (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
        ((heightFibre S (y + d)).card : ℝ) := by
    rw [hsplit]
    linarith [hC_comb, hC_expand, hBulk, hLeftAdd, hRightExcess, hBase_decomp]
  have hdiv_final : (1 + ε) * (q : ℝ) ≤
      (1 / (Fintype.card G : ℝ)) *
        ∑ y ∈ Finset.range (n - d),
          (ω.binAt (y / m) * (U * (q : ℝ)) / (m : ℝ) +
            (if y < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0)) *
          ((heightFibre S (y + d)).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htotal_num (show (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ) by positivity)
    have hcancel : (1 / (Fintype.card G : ℝ)) * ((1 + ε) * (Fintype.card G : ℝ) * (q : ℝ)) = (1 + ε) * (q : ℝ) := by
      calc (1 / (Fintype.card G : ℝ)) * ((1 + ε) * (Fintype.card G : ℝ) * (q : ℝ))
          = ((1 / (Fintype.card G : ℝ)) * (Fintype.card G : ℝ)) * ((1 + ε) * (q : ℝ)) := by ring
        _ = 1 * ((1 + ε) * (q : ℝ)) := by rw [one_div_mul_cancel hG_ne]
        _ = (1 + ε) * (q : ℝ) := one_mul _
    rw [hcancel] at hmul; exact hmul
  exact hdiv_final.trans hstep1

/-- Probabilistic existence of a deterministic partner sample `Y0` failing on at most
`8 / (ε² * q) * (n * |G|)` regular targets `(d, g)`. -/
lemma exists_good_partner_sample
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 0 < Fintype.card G)
    {ν : ℕ} (hν : 2 ≤ ν) (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (S : Finset (ℕ × G)) (β ω : HeightProfile ν)
    (hDom : Dominates S β m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))))
    (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hCPlus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CPlus β ω i e)
    (hCMinus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CMinus β ω i e)
    (hκ_le : ∀ j : Fin (ν * m),
      partnerKappa ω m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))) q j ≤ Fintype.card G) :
    let n := ν * m
    let U := Real.sqrt ((n : ℝ) * (Fintype.card G : ℝ))
    let κ := partnerKappa ω m ℓ U q
    let RegTargets : Finset (ℕ × G) :=
      ((Finset.range n).filter (fun d => IsRegular ν m ℓ d)) ×ˢ (Finset.univ : Finset G)
    ∃ Y0 : ProdSample G κ,
      let Efail := RegTargets.filter (fun D =>
        (∑ y : Fin n, ((Y0 y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q ∨
        (∑ y : Fin n, ((Y0 y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q)
      (Efail.card : ℝ) ≤ (8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
  classical
  intro n U κ RegTargets
  let Ω := ProdSample G κ
  haveI : ∀ j : Fin n, Nonempty (KSub G (κ j)) :=
    fun j => Fintype.card_pos_iff.mp (card_KSub_pos G (hκ_le j))
  have hΩ_pos_nat : 0 < Fintype.card Ω := Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos_nat
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let isBad : (ℕ × G) → Ω → Prop := fun D Y =>
    (∑ y : Fin n, ((Y y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q ∨
    (∑ y : Fin n, ((Y y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q
  -- For each D ∈ RegTargets, bound `#{Y : isBad D Y}` by `(8 / (ε² * q)) * |Ω|`
  have hbad_D : ∀ D ∈ RegTargets,
      (((Finset.univ : Finset Ω).filter (fun Y => isBad D Y)).card : ℝ) ≤
        (8 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) := by
    intro D hD
    simp only [RegTargets, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true] at hD
    obtain ⟨hd_lt, hd_reg⟩ := hD
    have hmp := mean_plus_ge hG hν m ℓ hℓ1 hℓm S β ω hDom q ε hCPlus D.1 hd_lt hd_reg D.2
    have hmm := mean_minus_ge hG hν m ℓ hℓ1 hℓm S β ω hDom q ε hCMinus D.1 hd_lt hd_reg D.2
    have hcp := prod_sum_chebyshev κ hκ_le hG (targetPlus S D.1 D.2) q ε hε0 hε1 hq_r hmp
    have hcm := prod_sum_chebyshev κ hκ_le hG (targetMinus S D.1 D.2) q ε hε0 hε1 hq_r hmm
    have hunion : (Finset.univ : Finset Ω).filter (fun Y => isBad D Y) ⊆
        ((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q)) ∪
        ((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q)) := by
      intro Y hY
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isBad] at hY ⊢
      exact hY
    have hcard_le : (((Finset.univ : Finset Ω).filter (fun Y => isBad D Y)).card : ℝ) ≤
        (((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q)).card : ℝ) +
        (((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have h1 : (((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q)).card : ℝ) ≤
        (4 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) := (div_le_iff₀ hΩ_pos).mp hcp
    have h2 : (((Finset.univ : Finset Ω).filter (fun Y => (∑ y : Fin n, ((Y y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q)).card : ℝ) ≤
        (4 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) := (div_le_iff₀ hΩ_pos).mp hcm
    have h8 : (4 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) +
        (4 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) =
        (8 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) := by ring
    linarith
  -- Double-count sum of `#{D ∈ RegTargets : isBad D Y}` over `Y : Ω`
  have hdouble :
      (∑ Y : Ω, ((RegTargets.filter (fun D => isBad D Y)).card : ℝ)) =
      ∑ D ∈ RegTargets, (((Finset.univ : Finset Ω).filter (fun Y => isBad D Y)).card : ℝ) := by
    have hnat : (∑ Y : Ω, (RegTargets.filter (fun D => isBad D Y)).card) =
        ∑ D ∈ RegTargets, ((Finset.univ : Finset Ω).filter (fun Y => isBad D Y)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hReg_card : (RegTargets.card : ℝ) ≤ (n : ℝ) * (Fintype.card G : ℝ) := by
    have h1 : RegTargets.card ≤ n * Fintype.card G := by
      dsimp [RegTargets]
      rw [Finset.card_product, Finset.card_univ]
      exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
    exact_mod_cast h1
  have hsum_le : (∑ Y : Ω, ((RegTargets.filter (fun D => isBad D Y)).card : ℝ)) ≤
      (Fintype.card Ω : ℝ) * ((8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ))) := by
    rw [hdouble]
    calc ∑ D ∈ RegTargets, (((Finset.univ : Finset Ω).filter (fun Y => isBad D Y)).card : ℝ)
        ≤ ∑ _D ∈ RegTargets, (8 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ) :=
          Finset.sum_le_sum hbad_D
      _ = (RegTargets.card : ℝ) * ((8 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) * (Fintype.card G : ℝ)) * ((8 / (ε ^ 2 * (q : ℝ))) * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right hReg_card (by positivity)
      _ = (Fintype.card Ω : ℝ) * ((8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ))) := by ring
  -- Pigeonhole: exists `Y0 : Ω` with `card ≤ bound`
  by_contra hnone
  have hgt_each : ∀ Y : Ω, (8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)) <
      ((RegTargets.filter (fun D => isBad D Y)).card : ℝ) := by
    intro Y
    by_contra hle
    push Not at hle
    exact hnone ⟨Y, hle⟩
  have hgt : (Fintype.card Ω : ℝ) * ((8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ))) <
      ∑ Y : Ω, ((RegTargets.filter (fun D => isBad D Y)).card : ℝ) := by
    calc (Fintype.card Ω : ℝ) * ((8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)))
        = ∑ _Y : Ω, (8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ Y : Ω, ((RegTargets.filter (fun D => isBad D Y)).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun Y _ => hgt_each Y)
  linarith

/-- Transport `simultaneous_hyperplane_cover` into the concrete coordinate group `Fin (2 * h) → ZMod q`. -/
lemma hyperplane_cover_vec
    (q : ℕ) [Fact q.Prime]
    {B Y D : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Nonempty D]
    (M : D → Finset (B × Y))
    (hcard : ∀ d, (M d).card = q + 1)
    (hleft : ∀ d b b' y, (b, y) ∈ M d → (b', y) ∈ M d → b = b')
    (hright : ∀ d b y y', (b, y) ∈ M d → (b, y') ∈ M d → y = y')
    (hdisj : ∀ d d' p, p ∈ M d → p ∈ M d' → d = d') :
    ∃ (h : ℕ) (P : B → Submodule (ZMod q) (Fin (2 * h) → ZMod q))
      (R : Y → Submodule (ZMod q) (Fin (2 * h) → ZMod q)),
      1 ≤ h ∧
      (∀ b, Nat.card (P b) = q ^ h) ∧
      (∀ y, Nat.card (R y) = q ^ (h - 1)) ∧
      (∀ b b', b ≠ b' → P b ⊔ P b' = ⊤) ∧
      (∀ d, ∀ v : Fin (2 * h) → ZMod q, ∃ p ∈ M d, v ∈ P p.1 ⊔ R p.2) := by
  classical
  obtain ⟨V, _, _, _, h, P0, R0, hh1, hdimV, hdimP, hdimR, hP_top, hcov⟩ :=
    simultaneous_hyperplane_cover q M hcard hleft hright hdisj
  let e : V ≃ₗ[ZMod q] (Fin (2 * h) → ZMod q) :=
    (Module.finBasisOfFinrankEq (ZMod q) V hdimV).equivFun
  let P : B → Submodule (ZMod q) (Fin (2 * h) → ZMod q) := fun b => (P0 b).map e.toLinearMap
  let R : Y → Submodule (ZMod q) (Fin (2 * h) → ZMod q) := fun y => (R0 y).map e.toLinearMap
  refine ⟨h, P, R, hh1, ?_, ?_, ?_, ?_⟩
  · intro b
    have hcard_eq : Nat.card (P b) = Nat.card (ZMod q) ^ Module.finrank (ZMod q) (P b) :=
      Module.natCard_eq_pow_finrank (K := ZMod q) (V := P b)
    have hfin : Module.finrank (ZMod q) (P b) = h :=
      (LinearEquiv.finrank_map_eq e (P0 b)).trans (hdimP b)
    rw [hcard_eq, hfin, Nat.card_eq_fintype_card, ZMod.card]
  · intro y
    have hcard_eq : Nat.card (R y) = Nat.card (ZMod q) ^ Module.finrank (ZMod q) (R y) :=
      Module.natCard_eq_pow_finrank (K := ZMod q) (V := R y)
    have hfin : Module.finrank (ZMod q) (R y) = h - 1 :=
      (LinearEquiv.finrank_map_eq e (R0 y)).trans (hdimR y)
    rw [hcard_eq, hfin, Nat.card_eq_fintype_card, ZMod.card]
  · intro b b' hne
    dsimp [P]
    rw [← Submodule.map_sup, hP_top b b' hne]
    exact Submodule.map_top e.toLinearMap |>.trans (LinearMap.range_eq_top.mpr e.surjective)
  · intro d v
    obtain ⟨p, hp, hv⟩ := hcov d (e.symm v)
    refine ⟨p, hp, ?_⟩
    dsimp [P, R]
    rw [← Submodule.map_sup]
    exact ⟨e.symm v, hv, e.apply_symm_apply v⟩

set_option maxHeartbeats 1200000 in
/-- **The Ruzsa-Split Infinitesimal Inductive Step.** -/
theorem ruzsa_split_step
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : 0 < Fintype.card G)
    {ν : ℕ} (hν : 2 ≤ ν) (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : 2 * ℓ ≤ m)
    (S E : Finset (ℕ × G))
    (hS_lt : ∀ p ∈ S, p.1 < ν * m)
    (hE_cov : ∀ d < ν * m, ∀ g : G, (d, g) ∉ E → IsMeasured S d g)
    (β ω : HeightProfile ν)
    (hDom : Dominates S β m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))))
    (p0 : ℕ) [Fact p0.Prime] [NeZero (p0 - 1)] (hp0 : 5 ≤ p0)
    (aR bR : ℕ) (hsum : aR + bR = p0 - 1)
    (q : ℕ) [Fact q.Prime]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hCPlus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CPlus β ω i e)
    (hCMinus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + ε ≤ CMinus β ω i e)
    (hκ_bound : ω.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ)) * (q : ℝ) / (ℓ : ℝ) + 1 ≤
      (Fintype.card G : ℝ))
    (hgood_pos : 2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ)) < 1) :
    let n := ν * m
    let M : ℝ := (p0 : ℝ) * ((p0 - 1 : ℕ) : ℝ)
    let α : ℝ := (aR : ℝ) / Real.sqrt M
    let γ : ℝ := (bR : ℝ) / Real.sqrt M
    let U := Real.sqrt ((n : ℝ) * (Fintype.card G : ℝ))
    ∃ (h : ℕ) (S' E' : Finset (ℕ × (G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q)))),
      1 ≤ h ∧
      (∀ p ∈ S', p.1 < n) ∧
      (∀ d < n, ∀ g' : G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q), (d, g') ∉ E' → IsMeasured S' d g') ∧
      Dominates S' ((β.smul α (by positivity)).add (ω.smul γ (by positivity))) m ℓ
        (Real.sqrt ((n : ℝ) * (Fintype.card (G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q)) : ℝ))) ∧
      ((S'.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        α * ((S.card : ℝ) / U) + γ * (ω.mass + (n : ℝ) / (U * (q : ℝ)))) ∧
      ((E'.card : ℝ) / ((n : ℝ) * (Fintype.card (G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q)) : ℝ)) ≤
        α ^ 2 * ((E.card : ℝ) / ((n : ℝ) * (Fintype.card G : ℝ))) +
        γ ^ 2 + 2 / ((p0 - 1 : ℕ) : ℝ) + 1 / (n : ℝ) +
        2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ)))) := by
  classical
  intro n M α γ U
  haveI : NeZero p0 := ⟨by omega⟩
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hℓm1 : ℓ ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hm_pos
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hU_pos : 0 < U := Real.sqrt_pos.mpr (by positivity)
  have hM_pos : 0 < M := by
    dsimp [M]
    have h1 : (0 : ℝ) < (p0 : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((p0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos h1 h2
  have hM_card : (Fintype.card (RuzsaGroup p0) : ℝ) = M := by
    dsimp [RuzsaGroup, M]
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
    ring
  -- Step 1: Ruzsa partition `R₁ = A ⊔ B` in `H = RuzsaGroup p0`
  obtain ⟨RP⟩ := exists_ruzsa_partition p0 hp0 aR bR hsum
  -- Step 2: Good partner sample `Y0`
  let κ := partnerKappa ω m ℓ U q
  have hκ_le : ∀ j : Fin n, κ j ≤ Fintype.card G :=
    fun j => partnerKappa_le_of_bound ω m ℓ hℓ1 hℓm1 hU_nn q (Fintype.card G) hκ_bound j
  obtain ⟨Y0, hY0_fail⟩ := exists_good_partner_sample hG hν m ℓ hℓ1 hℓm1 S β ω hDom q hq_pos ε hε0 hε1 hCPlus hCMinus hκ_le
  let RegD : Finset ℕ := (Finset.range n).filter (fun d => IsRegular ν m ℓ d)
  let NonRegD : Finset ℕ := (Finset.range n).filter (fun d => ¬ IsRegular ν m ℓ d)
  let RegTargets : Finset (ℕ × G) := RegD ×ˢ (Finset.univ : Finset G)
  let Efail : Finset (ℕ × G) := RegTargets.filter (fun D =>
    (∑ y : Fin n, ((Y0 y).1 ∩ targetPlus S D.1 D.2 y).card) ≤ q ∨
    (∑ y : Fin n, ((Y0 y).1 ∩ targetMinus S D.1 D.2 y).card) ≤ q)
  let Dgood : Finset (ℕ × G) := RegTargets \ Efail
  -- Show `Dgood` is nonempty from `hgood_pos`
  have hDgood_nonempty : Dgood.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hReg_sub : RegTargets ⊆ Efail := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hNonReg_card : (NonRegD.card : ℝ) ≤ 2 * (ν : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast card_nonRegular_le ν m ℓ hν hℓ1 hℓm1
    have hpart : RegD.card + NonRegD.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := fun d => IsRegular ν m ℓ d)
      rw [Finset.card_range] at this
      exact this
    have hReg_eq : (RegTargets.card : ℝ) = (RegD.card : ℝ) * (Fintype.card G : ℝ) := by
      dsimp [RegTargets]; rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have hle_ef : (RegTargets.card : ℝ) ≤ (Efail.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hReg_sub
    have hn_eq : (n : ℝ) = (ν : ℝ) * (m : ℝ) := by exact_mod_cast rfl
    have hsum_ge : (n : ℝ) * (Fintype.card G : ℝ) ≤
        (NonRegD.card : ℝ) * (Fintype.card G : ℝ) + (Efail.card : ℝ) := by
      have hp_r : (RegD.card : ℝ) + (NonRegD.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
      nlinarith
    have hnonreg_frac : (NonRegD.card : ℝ) * (Fintype.card G : ℝ) ≤
        (2 * (ℓ : ℝ) / (m : ℝ)) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (2 * (ℓ : ℝ) / (m : ℝ)) * ((n : ℝ) * (Fintype.card G : ℝ)) =
          2 * (ν : ℝ) * (ℓ : ℝ) * (Fintype.card G : ℝ) := by
        rw [hn_eq]; field_simp [hm_r]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hNonReg_card (Nat.cast_nonneg _)
    have hcontra : (n : ℝ) * (Fintype.card G : ℝ) ≤
        (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
      linarith [hY0_fail]
    have hpos : (0 : ℝ) < (n : ℝ) * (Fintype.card G : ℝ) := by positivity
    nlinarith
  -- Step 3: Build bipartite vertex sets and edge-disjoint matchings for `Dgood × Bool`
  let Bvert := { p : ℕ × G // p ∈ S }
  let Yset : Finset (ℕ × G) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun y => (Y0 y).1.image (fun g => (y.1, g)))
  let Yvert := { p : ℕ × G // p ∈ Yset }
  let IdxFin : Finset ((ℕ × G) × Bool) := Dgood ×ˢ (Finset.univ : Finset Bool)
  let Idx := { p : (ℕ × G) × Bool // p ∈ IdxFin }
  haveI : Nonempty Idx := by
    obtain ⟨D, hD⟩ := hDgood_nonempty
    exact ⟨⟨(D, true), Finset.mem_product.mpr ⟨hD, Finset.mem_univ true⟩⟩⟩
  have hYset_mem : ∀ (y : Fin n) (g : G), ((y.1, g) ∈ Yset) ↔ g ∈ (Y0 y).1 := by
    intro y g
    simp only [Yset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨y', g', hg', heq⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hy : y' = y := Fin.ext h1
      subst hy; subst h2; exact hg'
    · intro hg; exact ⟨y, g, hg, rfl⟩
  -- For each `idx : Idx`, build a matching of exact size `q + 1`
  have hex_M : ∀ idx : Idx,
      ∃ mset : Finset (Bvert × Yvert),
        mset.card = q + 1 ∧
        (∀ e ∈ mset,
          if idx.1.2 then
            e.1.1.1 + idx.1.1.1 = e.2.1.1 ∧ e.2.1.2 - e.1.1.2 = idx.1.1.2
          else
            e.2.1.1 + idx.1.1.1 = e.1.1.1 ∧ e.1.1.2 - e.2.1.2 = idx.1.1.2) := by
    intro idx
    rcases idx with ⟨⟨⟨d, g⟩, dir⟩, hDmem⟩
    have hD : (d, g) ∈ Dgood := (Finset.mem_product.mp hDmem).1
    have hD_reg : (d, g) ∈ RegTargets := (Finset.mem_sdiff.mp hD).1
    have hD_notfail : (d, g) ∉ Efail := (Finset.mem_sdiff.mp hD).2
    have hhits : q < ∑ y : Fin n, ((Y0 y).1 ∩ targetPlus S d g y).card ∧
        q < ∑ y : Fin n, ((Y0 y).1 ∩ targetMinus S d g y).card := by
      simp only [Efail, Finset.mem_filter, hD_reg, true_and, not_or, not_le] at hD_notfail
      exact hD_notfail
    cases dir with
    | true =>
      -- Full forward edge set
      let full : Finset (Bvert × Yvert) :=
        Finset.univ.filter (fun e : Bvert × Yvert => e.1.1.1 + d = e.2.1.1 ∧ e.2.1.2 - e.1.1.2 = g)
      -- Bijection from `Σ y : Fin n, {z // z ∈ (Y0 y).1 ∩ targetPlus S d g y}` into `full`
      let hits := (Finset.univ : Finset (Fin n)).biUnion
        (fun y => ((Y0 y).1 ∩ targetPlus S d g y).image (fun z => (y, z)))
      have hhits_card : hits.card = ∑ y : Fin n, ((Y0 y).1 ∩ targetPlus S d g y).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro y _
          exact Finset.card_image_of_injective _ (fun z1 z2 h => (Prod.mk.inj h).2)
        · intro y1 _ y2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hne (Prod.mk.inj heq).1.symm
      have hcard_full : hits.card ≤ full.card := by
        -- Construct an injection `hits → full`
        have hinj : ∀ p ∈ hits, ∃ e ∈ full, e.2.1 = (p.1.1, p.2) := by
          intro ⟨y, z⟩ hp
          simp only [hits, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
          obtain ⟨y', z', hz', heq⟩ := hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
          rw [Finset.mem_inter] at hz'
          have hz_Y : (y.1, z) ∈ Yset := (hYset_mem y z).mpr hz'.1
          have hz_T := hz'.2
          unfold targetPlus at hz_T
          split_ifs at hz_T with hdy
          · obtain ⟨sg, hsg, hadd⟩ := Finset.mem_image.mp hz_T
            have hs_S : (y.1 - d, sg) ∈ S := mem_heightFibre.mp hsg
            refine ⟨(⟨(y.1 - d, sg), hs_S⟩, ⟨(y.1, z), hz_Y⟩), ?_, rfl⟩
            simp only [full, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            rw [← hadd]; abel
          · exact absurd hz_T (Finset.notMem_empty _)
        let f : {p // p ∈ hits} → full := fun p => ⟨(hinj p.1 p.2).choose, (hinj p.1 p.2).choose_spec.1⟩
        have hf_inj : Function.Injective f := by
          intro p1 p2 heq
          have h1 := (hinj p1.1 p1.2).choose_spec.2
          have h2 := (hinj p2.1 p2.2).choose_spec.2
          have hval : (f p1).1 = (f p2).1 := congrArg Subtype.val heq
          dsimp [f] at hval
          rw [hval] at h1
          have hp := h1.symm.trans h2
          exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      obtain ⟨mset, hmset_sub, hmset_card⟩ :=
        Finset.exists_subset_card_eq (show q + 1 ≤ full.card by omega)
      refine ⟨mset, hmset_card, ?_⟩
      intro e he
      have hmem := hmset_sub he
      simp only [full, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    | false =>
      let full : Finset (Bvert × Yvert) :=
        Finset.univ.filter (fun e : Bvert × Yvert => e.2.1.1 + d = e.1.1.1 ∧ e.1.1.2 - e.2.1.2 = g)
      let hits := (Finset.univ : Finset (Fin n)).biUnion
        (fun y => ((Y0 y).1 ∩ targetMinus S d g y).image (fun z => (y, z)))
      have hhits_card : hits.card = ∑ y : Fin n, ((Y0 y).1 ∩ targetMinus S d g y).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro y _
          exact Finset.card_image_of_injective _ (fun z1 z2 h => (Prod.mk.inj h).2)
        · intro y1 _ y2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hne (Prod.mk.inj heq).1.symm
      have hcard_full : hits.card ≤ full.card := by
        have hinj : ∀ p ∈ hits, ∃ e ∈ full, e.2.1 = (p.1.1, p.2) := by
          intro ⟨y, z⟩ hp
          simp only [hits, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
          obtain ⟨y', z', hz', heq⟩ := hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
          rw [Finset.mem_inter] at hz'
          have hz_Y : (y.1, z) ∈ Yset := (hYset_mem y z).mpr hz'.1
          have hz_T := hz'.2
          unfold targetMinus at hz_T
          split_ifs at hz_T with hyd
          · obtain ⟨sg, hsg, hsub⟩ := Finset.mem_image.mp hz_T
            have hs_S : (y.1 + d, sg) ∈ S := mem_heightFibre.mp hsg
            refine ⟨(⟨(y.1 + d, sg), hs_S⟩, ⟨(y.1, z), hz_Y⟩), ?_, rfl⟩
            simp only [full, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hsub]; abel
          · exact absurd hz_T (Finset.notMem_empty _)
        let f : {p // p ∈ hits} → full := fun p => ⟨(hinj p.1 p.2).choose, (hinj p.1 p.2).choose_spec.1⟩
        have hf_inj : Function.Injective f := by
          intro p1 p2 heq
          have h1 := (hinj p1.1 p1.2).choose_spec.2
          have h2 := (hinj p2.1 p2.2).choose_spec.2
          have hval : (f p1).1 = (f p2).1 := congrArg Subtype.val heq
          dsimp [f] at hval
          rw [hval] at h1
          have hp := h1.symm.trans h2
          exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      obtain ⟨mset, hmset_sub, hmset_card⟩ :=
        Finset.exists_subset_card_eq (show q + 1 ≤ full.card by omega)
      refine ⟨mset, hmset_card, ?_⟩
      intro e he
      have hmem := hmset_sub he
      simp only [full, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
  let Mmatch : Idx → Finset (Bvert × Yvert) := fun idx => (hex_M idx).choose
  have hMatch_card : ∀ idx, (Mmatch idx).card = q + 1 := fun idx => (hex_M idx).choose_spec.1
  have hM_prop : ∀ idx e, e ∈ Mmatch idx →
      if idx.1.2 then
        e.1.1.1 + idx.1.1.1 = e.2.1.1 ∧ e.2.1.2 - e.1.1.2 = idx.1.1.2
      else
        e.2.1.1 + idx.1.1.1 = e.1.1.1 ∧ e.1.1.2 - e.2.1.2 = idx.1.1.2 :=
    fun idx e he => (hex_M idx).choose_spec.2 e he
  have hM_left : ∀ idx b b' y, (b, y) ∈ Mmatch idx → (b', y) ∈ Mmatch idx → b = b' := by
    intro idx b b' y h1 h2
    have hp1 := hM_prop idx (b, y) h1
    have hp2 := hM_prop idx (b', y) h2
    cases hdir : idx.1.2
    · rw [hdir] at hp1 hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      apply Subtype.ext; apply Prod.ext
      · omega
      · exact sub_left_injective (hp1.2.trans hp2.2.symm)
    · rw [hdir] at hp1 hp2; simp only [↓reduceIte] at hp1 hp2
      apply Subtype.ext; apply Prod.ext
      · omega
      · exact sub_right_injective (hp1.2.trans hp2.2.symm)
  have hM_right : ∀ idx b y y', (b, y) ∈ Mmatch idx → (b, y') ∈ Mmatch idx → y = y' := by
    intro idx b y y' h1 h2
    have hp1 := hM_prop idx (b, y) h1
    have hp2 := hM_prop idx (b, y') h2
    cases hdir : idx.1.2
    · rw [hdir] at hp1 hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      apply Subtype.ext; apply Prod.ext
      · omega
      · exact sub_right_injective (hp1.2.trans hp2.2.symm)
    · rw [hdir] at hp1 hp2; simp only [↓reduceIte] at hp1 hp2
      apply Subtype.ext; apply Prod.ext
      · omega
      · exact sub_left_injective (hp1.2.trans hp2.2.symm)
  have hM_disj : ∀ idx1 idx2 e, e ∈ Mmatch idx1 → e ∈ Mmatch idx2 → idx1 = idx2 := by
    intro idx1 idx2 e h1 h2
    have hp1 := hM_prop idx1 e h1
    have hp2 := hM_prop idx2 e h2
    have hd1_pos : 1 ≤ idx1.1.1.1 := by
      have hreg := (Finset.mem_sdiff.mp (Finset.mem_product.mp idx1.2).1).1
      simp only [RegTargets, RegD, Finset.mem_product, Finset.mem_filter] at hreg
      exact hreg.1.2.1
    have hd2_pos : 1 ≤ idx2.1.1.1 := by
      have hreg := (Finset.mem_sdiff.mp (Finset.mem_product.mp idx2.2).1).1
      simp only [RegTargets, RegD, Finset.mem_product, Finset.mem_filter] at hreg
      exact hreg.1.2.1
    apply Subtype.ext
    cases hdir1 : idx1.1.2 <;> cases hdir2 : idx2.1.2
    · rw [hdir1] at hp1; rw [hdir2] at hp2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      apply Prod.ext _ (hdir1.trans hdir2.symm)
      apply Prod.ext
      · omega
      · exact hp1.2.symm.trans hp2.2
    · rw [hdir1] at hp1; rw [hdir2] at hp2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      omega
    · rw [hdir1] at hp1; rw [hdir2] at hp2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      omega
    · rw [hdir1] at hp1; rw [hdir2] at hp2
      simp only [↓reduceIte] at hp1 hp2
      apply Prod.ext _ (hdir1.trans hdir2.symm)
      apply Prod.ext
      · omega
      · exact hp1.2.symm.trans hp2.2
  -- Step 4: Apply `hyperplane_cover_vec`
  obtain ⟨h, Psub, Rsub, hh1, hPcard, hRcard, hPtop, hcov⟩ :=
    hyperplane_cover_vec q Mmatch hMatch_card hM_left hM_right hM_disj
  let W := Fin (2 * h) → ZMod q
  let G' := G × RuzsaGroup p0 × W
  -- Step 5: Construct `S_old'` and `S_new'`
  let S_old : Finset (ℕ × G') :=
    (Finset.univ : Finset Bvert).biUnion fun b =>
      (RP.A ×ˢ (Psub b : Set W).toFinset).image fun xv => (b.1.1, (b.1.2, xv.1, xv.2))
  let S_new : Finset (ℕ × G') :=
    (Finset.univ : Finset Yvert).biUnion fun y =>
      (RP.B ×ˢ (Rsub y : Set W).toFinset).image fun zv => (y.1.1, (y.1.2, zv.1, zv.2))
  let S' : Finset (ℕ × G') := S_old ∪ S_new
  -- Membership characterizations
  have hmem_old : ∀ (j : ℕ) (g : G) (x : RuzsaGroup p0) (v : W),
      (j, (g, x, v)) ∈ S_old ↔ ∃ hs : (j, g) ∈ S, x ∈ RP.A ∧ v ∈ Psub ⟨(j, g), hs⟩ := by
    intro j g x v
    simp only [S_old, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Set.mem_toFinset, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨⟨j', g'⟩, hs⟩, ⟨x', v'⟩, ⟨hx, hv⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨hs, hx, hv⟩
    · rintro ⟨hs, hx, hv⟩
      exact ⟨⟨(j, g), hs⟩, (x, v), ⟨hx, hv⟩, rfl⟩
  have hmem_new : ∀ (j : ℕ) (g : G) (z : RuzsaGroup p0) (v : W),
      (j, (g, z, v)) ∈ S_new ↔ ∃ hy : (j, g) ∈ Yset, z ∈ RP.B ∧ v ∈ Rsub ⟨(j, g), hy⟩ := by
    intro j g z v
    simp only [S_new, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Set.mem_toFinset, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨⟨j', g'⟩, hy⟩, ⟨z', v'⟩, ⟨hz, hv⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨hy, hz, hv⟩
    · rintro ⟨hy, hz, hv⟩
      exact ⟨⟨(j, g), hy⟩, (z, v), ⟨hz, hv⟩, rfl⟩
  have hdisj_S : Disjoint S_old S_new := by
    rw [Finset.disjoint_left]
    intro ⟨j, ⟨g, x, v⟩⟩ ho hn
    rw [hmem_old] at ho; rw [hmem_new] at hn
    exact Finset.disjoint_left.mp RP.hAB_disj ho.2.1 hn.2.1
  -- Exact height fibre cardinality of `S'`
  have hfibre_S' : ∀ j : Fin n,
      (heightFibre S' j.1).card =
        (heightFibre S j.1).card * aR * q ^ h + κ j * bR * q ^ (h - 1) := by
    intro j
    let fold_j : Finset G' := heightFibre S_old j.1
    let fnew_j : Finset G' := heightFibre S_new j.1
    have hf_union : heightFibre S' j.1 = fold_j ∪ fnew_j := by
      ext ⟨g, r, v⟩
      simp only [fold_j, fnew_j, Finset.mem_union, mem_heightFibre, S']
    have hf_disj : Disjoint fold_j fnew_j := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_heightFibre] at hp1 hp2
      exact Finset.disjoint_left.mp hdisj_S hp1 hp2
    rw [hf_union, Finset.card_union_of_disjoint hf_disj]
    have hcard_old_j : fold_j.card = (heightFibre S j.1).card * aR * q ^ h := by
      have heq : fold_j = (heightFibre S j.1).biUnion (fun g =>
          if hs : (j.1, g) ∈ S then
            (RP.A ×ˢ (Psub ⟨(j.1, g), hs⟩ : Set W).toFinset).image (fun xv => (g, xv.1, xv.2))
          else ∅) := by
        ext ⟨g, x, v⟩
        simp only [fold_j, mem_heightFibre, hmem_old, Finset.mem_biUnion]
        constructor
        · rintro ⟨hs, hx, hv⟩
          refine ⟨g, hs, ?_⟩
          rw [dif_pos hs]
          exact Finset.mem_image.mpr ⟨(x, v), Finset.mem_product.mpr ⟨hx, Set.mem_toFinset.mpr hv⟩, rfl⟩
        · rintro ⟨g', hg', hmem⟩
          have hs : (j.1, g') ∈ S := hg'
          rw [dif_pos hs] at hmem
          obtain ⟨⟨x', v'⟩, hprod, heq⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, rfl, rfl⟩ := heq
          rw [Finset.mem_product, Set.mem_toFinset] at hprod
          exact ⟨hs, hprod.1, hprod.2⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ g ∈ heightFibre S j.1,
            (if hs : (j.1, g) ∈ S then
              (RP.A ×ˢ (Psub ⟨(j.1, g), hs⟩ : Set W).toFinset).image (fun xv => (g, xv.1, xv.2))
            else ∅).card = aR * q ^ h := by
          intro g hg
          have hs : (j.1, g) ∈ S := mem_heightFibre.mp hg
          rw [dif_pos hs, Finset.card_image_of_injective _ (fun a b hab => by
            simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2.1 hab.2.2)]
          rw [Finset.card_product, RP.hA_card, Set.toFinset_card, ← Nat.card_eq_fintype_card]
          have hc : Nat.card (Psub ⟨(j.1, g), hs⟩ : Set W) = q ^ h := hPcard ⟨(j.1, g), hs⟩
          rw [hc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
      · intro g1 _ g2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨g, x, v⟩ h1 h2
        dsimp only at h1 h2
        split_ifs at h1 with hs1
        · obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
          split_ifs at h2 with hs2
          · obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
            exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
          · exact absurd h2 (Finset.notMem_empty _)
        · exact absurd h1 (Finset.notMem_empty _)
    have hcard_new_j : fnew_j.card = κ j * bR * q ^ (h - 1) := by
      have heq : fnew_j = (Y0 j).1.biUnion (fun g =>
          if hy : (j.1, g) ∈ Yset then
            (RP.B ×ˢ (Rsub ⟨(j.1, g), hy⟩ : Set W).toFinset).image (fun zv => (g, zv.1, zv.2))
          else ∅) := by
        ext ⟨g, z, v⟩
        simp only [fnew_j, mem_heightFibre, hmem_new, Finset.mem_biUnion]
        constructor
        · rintro ⟨hy, hz, hv⟩
          refine ⟨g, (hYset_mem j g).mp hy, ?_⟩
          rw [dif_pos hy]
          exact Finset.mem_image.mpr ⟨(z, v), Finset.mem_product.mpr ⟨hz, Set.mem_toFinset.mpr hv⟩, rfl⟩
        · rintro ⟨g', hg', hmem⟩
          have hy : (j.1, g') ∈ Yset := (hYset_mem j g').mpr hg'
          rw [dif_pos hy] at hmem
          obtain ⟨⟨z', v'⟩, hprod, heq⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, rfl, rfl⟩ := heq
          rw [Finset.mem_product, Set.mem_toFinset] at hprod
          exact ⟨hy, hprod.1, hprod.2⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ g ∈ (Y0 j).1,
            (if hy : (j.1, g) ∈ Yset then
              (RP.B ×ˢ (Rsub ⟨(j.1, g), hy⟩ : Set W).toFinset).image (fun zv => (g, zv.1, zv.2))
            else ∅).card = bR * q ^ (h - 1) := by
          intro g hg
          have hy : (j.1, g) ∈ Yset := (hYset_mem j g).mpr hg
          rw [dif_pos hy, Finset.card_image_of_injective _ (fun a b hab => by
            simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2.1 hab.2.2)]
          rw [Finset.card_product, RP.hB_card, Set.toFinset_card, ← Nat.card_eq_fintype_card]
          have hc : Nat.card (Rsub ⟨(j.1, g), hy⟩ : Set W) = q ^ (h - 1) := hRcard ⟨(j.1, g), hy⟩
          rw [hc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, (Y0 j).2]; ring
      · intro g1 _ g2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨g, z, v⟩ h1 h2
        dsimp only at h1 h2
        split_ifs at h1 with hy1
        · obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
          split_ifs at h2 with hy2
          · obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
            exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
          · exact absurd h2 (Finset.notMem_empty _)
        · exact absurd h1 (Finset.notMem_empty _)
    rw [hcard_old_j, hcard_new_j]
  -- Step 6: Build exception set `E'`
  let E_axes : Finset (ℕ × G') :=
    ((Finset.range n ×ˢ (Finset.univ : Finset G)) ×ˢ (RP.Axes ×ˢ (Finset.univ : Finset W))).image
      (fun p => (p.1.1, (p.1.2, p.2.1, p.2.2)))
  let E_zero : Finset (ℕ × G') :=
    ((({0} : Finset ℕ) ×ˢ (Finset.univ : Finset G)) ×ˢ ((Finset.univ : Finset (RuzsaGroup p0)) ×ˢ (Finset.univ : Finset W))).image
      (fun p => (p.1.1, (p.1.2, p.2.1, p.2.2)))
  let E_BB : Finset (ℕ × G') :=
    ((Finset.range n ×ˢ (Finset.univ : Finset G)) ×ˢ (RP.R_BB ×ˢ (Finset.univ : Finset W))).image
      (fun p => (p.1.1, (p.1.2, p.2.1, p.2.2)))
  let E_AA : Finset (ℕ × G') :=
    (E ×ˢ (RP.R_AA ×ˢ (Finset.univ : Finset W))).image
      (fun p => (p.1.1, (p.1.2, p.2.1, p.2.2)))
  let E_cross : Finset (ℕ × G') :=
    (((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail) ×ˢ ((RP.R_BA ∪ RP.R_AB) ×ˢ (Finset.univ : Finset W))).image
      (fun p => (p.1.1, (p.1.2, p.2.1, p.2.2)))
  let E' : Finset (ℕ × G') := E_axes ∪ (E_zero ∪ (E_BB ∪ (E_AA ∪ E_cross)))
  -- Useful identities for `|G'|` and `U'`
  have hW_card : Fintype.card W = q ^ (2 * h) := by
    dsimp [W]; rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  have hG'_card : (Fintype.card G' : ℝ) = (Fintype.card G : ℝ) * M * ((q : ℝ) ^ h * (q : ℝ) ^ h) := by
    dsimp [G']
    rw [Fintype.card_prod, Fintype.card_prod, hW_card, two_mul, pow_add, Nat.cast_mul, Nat.cast_mul,
        hM_card, Nat.cast_mul, Nat.cast_pow]
    ring
  let U' := Real.sqrt ((n : ℝ) * (Fintype.card G' : ℝ))
  have hU'_eq : U' = U * Real.sqrt M * (q : ℝ) ^ h := by
    dsimp [U', U]
    rw [hG'_card]
    have hre : (n : ℝ) * ((Fintype.card G : ℝ) * M * ((q : ℝ) ^ h * (q : ℝ) ^ h)) =
        ((n : ℝ) * (Fintype.card G : ℝ)) * M * ((q : ℝ) ^ h * (q : ℝ) ^ h) := by ring
    rw [hre, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have hU'_pos : 0 < U' := by
    rw [hU'_eq]
    have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    exact mul_pos (mul_pos hU_pos (Real.sqrt_pos.mpr hM_pos)) (pow_pos hq_r h)
  have hS'_lt : ∀ p ∈ S', p.1 < n := by
    intro ⟨j, ⟨g, r, v⟩⟩ hp
    rcases Finset.mem_union.mp hp with ho | hn
    · rw [hmem_old] at ho; exact hS_lt (j, g) ho.1
    · rw [hmem_new] at hn
      simp only [Yset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hn
      obtain ⟨⟨y, g', _, heq⟩, _, _⟩ := hn
      rw [← (Prod.mk.inj heq).1]; exact y.2
  -- Package the 6 outputs!
  refine ⟨h, S', E', hh1, hS'_lt, ?_, ?_, ?_, ?_⟩
  · -- (1) Coverage of every `(d, (g, r, v)) ∉ E'` with `d < n`
    intro d hd ⟨g, r, v⟩ hnotE'
    have hnot_axes : (d, (g, r, v)) ∉ E_axes := fun hm => hnotE' (Finset.mem_union_left _ hm)
    have hnot_zero : (d, (g, r, v)) ∉ E_zero := fun hm => hnotE' (Finset.mem_union_right _ (Finset.mem_union_left _ hm))
    have hnot_BB : (d, (g, r, v)) ∉ E_BB := fun hm => hnotE' (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hm)))
    have hnot_AA : (d, (g, r, v)) ∉ E_AA := fun hm => hnotE' (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hm))))
    have hnot_cross : (d, (g, r, v)) ∉ E_cross := fun hm => hnotE' (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hm))))
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      apply hnot_zero
      exact Finset.mem_image.mpr ⟨((0, g), (r, v)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ g⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ v⟩⟩, rfl⟩
    rcases RP.hcov r with hrA | hrAA | hrBA | hrAB | hrBB
    · exfalso; apply hnot_axes
      exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_univ g⟩,
          Finset.mem_product.mpr ⟨hrA, Finset.mem_univ v⟩⟩, rfl⟩
    · -- Case `r ∈ R_AA`
      have hnotE : (d, g) ∉ E := by
        intro hmem; apply hnot_AA
        exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
          Finset.mem_product.mpr ⟨hmem, Finset.mem_product.mpr ⟨hrAA, Finset.mem_univ v⟩⟩, rfl⟩
      obtain ⟨s1, hs1, s2, hs2, hs_diff, hs_g⟩ := hE_cov d hd g hnotE
      obtain ⟨x1, hx1, x2, hx2, _, hx_r⟩ := RP.hAA_rep r hrAA
      have hs_ne : (⟨s1, hs1⟩ : Bvert) ≠ ⟨s2, hs2⟩ := by
        intro heq
        have h1 := congrArg (fun b : Bvert => b.1.1) heq
        dsimp at h1; omega
      have hv_sup : v ∈ Psub ⟨s1, hs1⟩ ⊔ Psub ⟨s2, hs2⟩ := by
        rw [hPtop _ _ hs_ne]; trivial
      obtain ⟨v1, hv1, v2, hv2, hv_add⟩ := Submodule.mem_sup.mp hv_sup
      have hv2_neg : -v2 ∈ Psub ⟨s2, hs2⟩ := Submodule.neg_mem _ hv2
      refine ⟨(s1.1, (s1.2, x1, v1)), Finset.mem_union_left _ ((hmem_old _ _ _ _).mpr ⟨hs1, hx1, hv1⟩),
              (s2.1, (s2.2, x2, -v2)), Finset.mem_union_left _ ((hmem_old _ _ _ _).mpr ⟨hs2, hx2, hv2_neg⟩),
              hs_diff, ?_⟩
      apply Prod.ext hs_g
      apply Prod.ext hx_r
      change v1 - (-v2) = v
      rw [sub_neg_eq_add, hv_add]
    · -- Case `r ∈ R_BA`: forward matching
      have hD_good : (d, g) ∈ Dgood := by
        have hreg : IsRegular ν m ℓ d := by
          by_contra hnr
          apply hnot_cross
          exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
            Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnr⟩, Finset.mem_univ g⟩),
              Finset.mem_product.mpr ⟨Finset.mem_union_left _ hrBA, Finset.mem_univ v⟩⟩, rfl⟩
        have hnotf : (d, g) ∉ Efail := by
          intro hf
          apply hnot_cross
          exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
            Finset.mem_product.mpr ⟨Finset.mem_union_right _ hf,
              Finset.mem_product.mpr ⟨Finset.mem_union_left _ hrBA, Finset.mem_univ v⟩⟩, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hreg⟩, Finset.mem_univ g⟩, hnotf⟩
      obtain ⟨x, hx, z, hz, hzx⟩ := RP.hBA_rep r hrBA
      let idxT : Idx := ⟨((d, g), true), Finset.mem_product.mpr ⟨hD_good, Finset.mem_univ true⟩⟩
      obtain ⟨⟨b, y⟩, hby, hv_sup⟩ := hcov idxT (-v)
      have hprop := hM_prop idxT (b, y) hby
      dsimp only [idxT] at hprop
      simp only [↓reduceIte] at hprop
      obtain ⟨vp, hvp, vr, hvr, hv_add⟩ := Submodule.mem_sup.mp hv_sup
      have hvr_neg : -vr ∈ Rsub y := Submodule.neg_mem _ hvr
      refine ⟨(y.1.1, (y.1.2, z, -vr)), Finset.mem_union_right _ ((hmem_new _ _ _ _).mpr ⟨y.2, hz, hvr_neg⟩),
              (b.1.1, (b.1.2, x, vp)), Finset.mem_union_left _ ((hmem_old _ _ _ _).mpr ⟨b.2, hx, hvp⟩),
              hprop.1, ?_⟩
      apply Prod.ext hprop.2
      apply Prod.ext hzx
      change (-vr) - vp = v
      have hneg : -(vp + vr) = v := by rw [hv_add, neg_neg]
      rw [← hneg]; abel
    · -- Case `r ∈ R_AB`: backward matching
      have hD_good : (d, g) ∈ Dgood := by
        have hreg : IsRegular ν m ℓ d := by
          by_contra hnr
          apply hnot_cross
          exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
            Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnr⟩, Finset.mem_univ g⟩),
              Finset.mem_product.mpr ⟨Finset.mem_union_right _ hrAB, Finset.mem_univ v⟩⟩, rfl⟩
        have hnotf : (d, g) ∉ Efail := by
          intro hf
          apply hnot_cross
          exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
            Finset.mem_product.mpr ⟨Finset.mem_union_right _ hf,
              Finset.mem_product.mpr ⟨Finset.mem_union_right _ hrAB, Finset.mem_univ v⟩⟩, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hreg⟩, Finset.mem_univ g⟩, hnotf⟩
      obtain ⟨x, hx, z, hz, hxz⟩ := RP.hAB_rep r hrAB
      let idxF : Idx := ⟨((d, g), false), Finset.mem_product.mpr ⟨hD_good, Finset.mem_univ false⟩⟩
      obtain ⟨⟨b, y⟩, hby, hv_sup⟩ := hcov idxF v
      have hprop := hM_prop idxF (b, y) hby
      dsimp only [idxF] at hprop
      simp only [Bool.false_eq_true, ↓reduceIte] at hprop
      obtain ⟨vp, hvp, vr, hvr, hv_add⟩ := Submodule.mem_sup.mp hv_sup
      have hvr_neg : -vr ∈ Rsub y := Submodule.neg_mem _ hvr
      refine ⟨(b.1.1, (b.1.2, x, vp)), Finset.mem_union_left _ ((hmem_old _ _ _ _).mpr ⟨b.2, hx, hvp⟩),
              (y.1.1, (y.1.2, z, -vr)), Finset.mem_union_right _ ((hmem_new _ _ _ _).mpr ⟨y.2, hz, hvr_neg⟩),
              hprop.1, ?_⟩
      apply Prod.ext hprop.2
      apply Prod.ext hxz
      change vp - (-vr) = v
      rw [sub_neg_eq_add, hv_add]
    · exfalso; apply hnot_BB
      exact Finset.mem_image.mpr ⟨((d, g), (r, v)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd, Finset.mem_univ g⟩,
          Finset.mem_product.mpr ⟨hrBB, Finset.mem_univ v⟩⟩, rfl⟩
  · -- (2) `Dominates S' β' m ℓ U'`
    have hq_pow_split : (q : ℝ) ^ h = (q : ℝ) * (q : ℝ) ^ (h - 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hα_U' : α * U' = U * (aR : ℝ) * (q : ℝ) ^ h := by
      rw [hU'_eq]; dsimp [α]
      have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hsq]
    have hγ_U' : γ * U' = (U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
      rw [hU'_eq, hq_pow_split]; dsimp [γ]
      have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hsq]
    refine ⟨?_, ?_, ?_⟩
    · -- Bin floor
      intro a j hlo hhi
      have hj_lt : j < n := by
        have : (a.1 + 1) * m ≤ ν * m := Nat.mul_le_mul_right m a.2
        omega
      have hj_div : j / m = a.1 := by
        have h1 : a.1 ≤ j / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo
        have h2 : j / m < a.1 + 1 := Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hcard := hfibre_S' ⟨j, hj_lt⟩
      have hcard_r : ((heightFibre S' j).card : ℝ) =
          ((heightFibre S j).card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h +
          (κ ⟨j, hj_lt⟩ : ℝ) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
        exact_mod_cast hcard
      rw [hcard_r]
      have h1 : β.bins a * U / (m : ℝ) ≤ ((heightFibre S j).card : ℝ) := hDom.1 a j hlo hhi
      have h2 : ω.bins a * (U * (q : ℝ)) / (m : ℝ) ≤ (κ ⟨j, hj_lt⟩ : ℝ) := by
        have hle := partnerTarget_le_partnerKappa ω m ℓ U q ⟨j, hj_lt⟩
        unfold partnerTarget at hle
        rw [hj_div, ω.binAt_of_lt a.2] at hle
        have hL_nn : 0 ≤ if j < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
          split_ifs
          · exact div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
          · exact le_rfl
        have hR_nn : 0 ≤ if n - ℓ ≤ j then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
          split_ifs
          · exact div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
          · exact le_rfl
        linarith
      have hpart1 : (α * β.bins a) * U' / (m : ℝ) ≤ ((heightFibre S j).card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h := by
        have heq : (α * β.bins a) * U' / (m : ℝ) = (β.bins a * U / (m : ℝ)) * (aR : ℝ) * (q : ℝ) ^ h := by
          calc (α * β.bins a) * U' / (m : ℝ) = β.bins a * (α * U') / (m : ℝ) := by ring
            _ = β.bins a * (U * (aR : ℝ) * (q : ℝ) ^ h) / (m : ℝ) := by rw [hα_U']
            _ = (β.bins a * U / (m : ℝ)) * (aR : ℝ) * (q : ℝ) ^ h := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg aR)) (by positivity)
      have hpart2 : (γ * ω.bins a) * U' / (m : ℝ) ≤ (κ ⟨j, hj_lt⟩ : ℝ) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
        have heq : (γ * ω.bins a) * U' / (m : ℝ) = (ω.bins a * (U * (q : ℝ)) / (m : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
          calc (γ * ω.bins a) * U' / (m : ℝ) = ω.bins a * (γ * U') / (m : ℝ) := by ring
            _ = ω.bins a * ((U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1)) / (m : ℝ) := by rw [hγ_U']
            _ = (ω.bins a * (U * (q : ℝ)) / (m : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg bR)) (by positivity)
      change (α * β.bins a + γ * ω.bins a) * U' / (m : ℝ) ≤ _
      have hdist : (α * β.bins a + γ * ω.bins a) * U' / (m : ℝ) =
          (α * β.bins a) * U' / (m : ℝ) + (γ * ω.bins a) * U' / (m : ℝ) := by ring
      linarith
    · -- Left atom excess on `j ∈ range ℓ`
      have hbin0 : (((β.smul α (by positivity)).add (ω.smul γ (by positivity))).binAt 0) =
          α * β.binAt 0 + γ * ω.binAt 0 := by
        rw [HeightProfile.binAt_add, HeightProfile.binAt_smul, HeightProfile.binAt_smul]
      rw [hbin0]
      change (α * β.atomL + γ * ω.atomL) * U' ≤ _
      have hsum_split :
          ∑ j ∈ Finset.range ℓ, (((heightFibre S' j).card : ℝ) - (α * β.binAt 0 + γ * ω.binAt 0) * U' / (m : ℝ)) =
          ((aR : ℝ) * (q : ℝ) ^ h) *
            (∑ j ∈ Finset.range ℓ, (((heightFibre S j).card : ℝ) - β.binAt 0 * U / (m : ℝ))) +
          ((bR : ℝ) * (q : ℝ) ^ (h - 1)) *
            (∑ j ∈ Finset.range ℓ,
              if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt 0 * (U * (q : ℝ)) / (m : ℝ)) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hj_lt : j < n := by dsimp [n]; nlinarith
        rw [dif_pos hj_lt]
        have hcard_r : ((heightFibre S' j).card : ℝ) =
            ((heightFibre S j).card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h +
            (κ ⟨j, hj_lt⟩ : ℝ) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
          exact_mod_cast hfibre_S' ⟨j, hj_lt⟩
        rw [hcard_r]
        have heq1 : (α * β.binAt 0) * U' / (m : ℝ) = (β.binAt 0 * U / (m : ℝ)) * ((aR : ℝ) * (q : ℝ) ^ h) := by
          calc (α * β.binAt 0) * U' / (m : ℝ) = β.binAt 0 * (α * U') / (m : ℝ) := by ring
            _ = β.binAt 0 * (U * (aR : ℝ) * (q : ℝ) ^ h) / (m : ℝ) := by rw [hα_U']
            _ = _ := by ring
        have heq2 : (γ * ω.binAt 0) * U' / (m : ℝ) =
            (ω.binAt 0 * (U * (q : ℝ)) / (m : ℝ)) * ((bR : ℝ) * (q : ℝ) ^ (h - 1)) := by
          calc (γ * ω.binAt 0) * U' / (m : ℝ) = ω.binAt 0 * (γ * U') / (m : ℝ) := by ring
            _ = ω.binAt 0 * ((U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1)) / (m : ℝ) := by rw [hγ_U']
            _ = _ := by ring
        have hdist : (α * β.binAt 0 + γ * ω.binAt 0) * U' / (m : ℝ) =
            (α * β.binAt 0) * U' / (m : ℝ) + (γ * ω.binAt 0) * U' / (m : ℝ) := by ring
        rw [hdist, heq1, heq2]; ring
      rw [hsum_split]
      have h1 : α * β.atomL * U' ≤ ((aR : ℝ) * (q : ℝ) ^ h) *
          (∑ j ∈ Finset.range ℓ, (((heightFibre S j).card : ℝ) - β.binAt 0 * U / (m : ℝ))) := by
        have heq : α * β.atomL * U' = ((aR : ℝ) * (q : ℝ) ^ h) * (β.atomL * U) := by
          calc α * β.atomL * U' = β.atomL * (α * U') := by ring
            _ = β.atomL * (U * (aR : ℝ) * (q : ℝ) ^ h) := by rw [hα_U']
            _ = _ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hDom.2.1 (by positivity)
      have h2 : γ * ω.atomL * U' ≤ ((bR : ℝ) * (q : ℝ) ^ (h - 1)) *
          (∑ j ∈ Finset.range ℓ,
            if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt 0 * (U * (q : ℝ)) / (m : ℝ)) else 0) := by
        have hsum_ge : ω.atomL * (U * (q : ℝ)) ≤
            ∑ j ∈ Finset.range ℓ,
              if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt 0 * (U * (q : ℝ)) / (m : ℝ)) else 0 := by
          have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc ω.atomL * (U * (q : ℝ))
              = ∑ _j ∈ Finset.range ℓ, ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hℓ_r]
            _ ≤ ∑ j ∈ Finset.range ℓ,
                  if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt 0 * (U * (q : ℝ)) / (m : ℝ)) else 0 := by
                apply Finset.sum_le_sum
                intro j hj
                rw [Finset.mem_range] at hj
                have hj_lt : j < n := by dsimp [n]; nlinarith
                rw [dif_pos hj_lt]
                have hle := partnerTarget_le_partnerKappa ω m ℓ U q ⟨j, hj_lt⟩
                unfold partnerTarget at hle
                have hj0 : j / m = 0 := Nat.div_eq_of_lt (by omega)
                rw [hj0, if_pos hj] at hle
                have hR_nn : 0 ≤ if n - ℓ ≤ j then ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
                  split_ifs
                  · exact div_nonneg (mul_nonneg ω.hatomR (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
                  · exact le_rfl
                linarith
        have heq : γ * ω.atomL * U' = ((bR : ℝ) * (q : ℝ) ^ (h - 1)) * (ω.atomL * (U * (q : ℝ))) := by
          calc γ * ω.atomL * U' = ω.atomL * (γ * U') := by ring
            _ = ω.atomL * ((U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1)) := by rw [hγ_U']
            _ = _ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      linarith
    · -- Right atom excess on `j ∈ Ico (n - ℓ) n`
      have hbinR : (((β.smul α (by positivity)).add (ω.smul γ (by positivity))).binAt (ν - 1)) =
          α * β.binAt (ν - 1) + γ * ω.binAt (ν - 1) := by
        rw [HeightProfile.binAt_add, HeightProfile.binAt_smul, HeightProfile.binAt_smul]
      rw [hbinR]
      change (α * β.atomR + γ * ω.atomR) * U' ≤ _
      have hsum_split :
          ∑ j ∈ Finset.Ico (n - ℓ) n, (((heightFibre S' j).card : ℝ) - (α * β.binAt (ν - 1) + γ * ω.binAt (ν - 1)) * U' / (m : ℝ)) =
          ((aR : ℝ) * (q : ℝ) ^ h) *
            (∑ j ∈ Finset.Ico (n - ℓ) n, (((heightFibre S j).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ))) +
          ((bR : ℝ) * (q : ℝ) ^ (h - 1)) *
            (∑ j ∈ Finset.Ico (n - ℓ) n,
              if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt (ν - 1) * (U * (q : ℝ)) / (m : ℝ)) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [dif_pos hj.2]
        have hcard_r : ((heightFibre S' j).card : ℝ) =
            ((heightFibre S j).card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h +
            (κ ⟨j, hj.2⟩ : ℝ) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
          exact_mod_cast hfibre_S' ⟨j, hj.2⟩
        rw [hcard_r]
        have heq1 : (α * β.binAt (ν - 1)) * U' / (m : ℝ) = (β.binAt (ν - 1) * U / (m : ℝ)) * ((aR : ℝ) * (q : ℝ) ^ h) := by
          calc (α * β.binAt (ν - 1)) * U' / (m : ℝ) = β.binAt (ν - 1) * (α * U') / (m : ℝ) := by ring
            _ = β.binAt (ν - 1) * (U * (aR : ℝ) * (q : ℝ) ^ h) / (m : ℝ) := by rw [hα_U']
            _ = _ := by ring
        have heq2 : (γ * ω.binAt (ν - 1)) * U' / (m : ℝ) =
            (ω.binAt (ν - 1) * (U * (q : ℝ)) / (m : ℝ)) * ((bR : ℝ) * (q : ℝ) ^ (h - 1)) := by
          calc (γ * ω.binAt (ν - 1)) * U' / (m : ℝ) = ω.binAt (ν - 1) * (γ * U') / (m : ℝ) := by ring
            _ = ω.binAt (ν - 1) * ((U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1)) / (m : ℝ) := by rw [hγ_U']
            _ = _ := by ring
        have hdist : (α * β.binAt (ν - 1) + γ * ω.binAt (ν - 1)) * U' / (m : ℝ) =
            (α * β.binAt (ν - 1)) * U' / (m : ℝ) + (γ * ω.binAt (ν - 1)) * U' / (m : ℝ) := by ring
        rw [hdist, heq1, heq2]; ring
      rw [hsum_split]
      have h1 : α * β.atomR * U' ≤ ((aR : ℝ) * (q : ℝ) ^ h) *
          (∑ j ∈ Finset.Ico (n - ℓ) n, (((heightFibre S j).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ))) := by
        have heq : α * β.atomR * U' = ((aR : ℝ) * (q : ℝ) ^ h) * (β.atomR * U) := by
          calc α * β.atomR * U' = β.atomR * (α * U') := by ring
            _ = β.atomR * (U * (aR : ℝ) * (q : ℝ) ^ h) := by rw [hα_U']
            _ = _ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hDom.2.2 (by positivity)
      have h2 : γ * ω.atomR * U' ≤ ((bR : ℝ) * (q : ℝ) ^ (h - 1)) *
          (∑ j ∈ Finset.Ico (n - ℓ) n,
            if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt (ν - 1) * (U * (q : ℝ)) / (m : ℝ)) else 0) := by
        have hsum_ge : ω.atomR * (U * (q : ℝ)) ≤
            ∑ j ∈ Finset.Ico (n - ℓ) n,
              if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt (ν - 1) * (U * (q : ℝ)) / (m : ℝ)) else 0 := by
          have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hlen : n - (n - ℓ) = ℓ := by
            have : ℓ ≤ n := by dsimp [n]; nlinarith
            omega
          calc ω.atomR * (U * (q : ℝ))
              = ∑ _j ∈ Finset.Ico (n - ℓ) n, ω.atomR * (U * (q : ℝ)) / (ℓ : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, hlen, nsmul_eq_mul]; field_simp [hℓ_r]
            _ ≤ ∑ j ∈ Finset.Ico (n - ℓ) n,
                  if hj : j < n then ((κ ⟨j, hj⟩ : ℝ) - ω.binAt (ν - 1) * (U * (q : ℝ)) / (m : ℝ)) else 0 := by
                apply Finset.sum_le_sum
                intro j hj
                rw [Finset.mem_Ico] at hj
                rw [dif_pos hj.2]
                have hle := partnerTarget_le_partnerKappa ω m ℓ U q ⟨j, hj.2⟩
                unfold partnerTarget at hle
                have hjR : j / m = ν - 1 := by
                  have hlo : (ν - 1) * m ≤ j := by
                    have : (ν - 1) * m + m = ν * m := by
                      have : (ν - 1) + 1 = ν := by omega
                      calc (ν - 1) * m + m = ((ν - 1) + 1) * m := by ring
                        _ = ν * m := by rw [this]
                    omega
                  have h1 : ν - 1 ≤ j / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo
                  have h2 : j / m < ν := Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [n] at *; omega)
                  omega
                rw [hjR, if_pos hj.1] at hle
                have hL_nn : 0 ≤ if j < ℓ then ω.atomL * (U * (q : ℝ)) / (ℓ : ℝ) else 0 := by
                  split_ifs
                  · exact div_nonneg (mul_nonneg ω.hatomL (mul_nonneg hU_nn (Nat.cast_nonneg q))) (Nat.cast_nonneg ℓ)
                  · exact le_rfl
                linarith
        have heq : γ * ω.atomR * U' = ((bR : ℝ) * (q : ℝ) ^ (h - 1)) * (ω.atomR * (U * (q : ℝ))) := by
          calc γ * ω.atomR * U' = ω.atomR * (γ * U') := by ring
            _ = ω.atomR * ((U * (q : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1)) := by rw [hγ_U']
            _ = _ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      linarith
  · -- (3) Normalized cardinality bound `|S'| / U' ≤ α * (|S| / U) + γ * (|ω| + n / (U * q))`
    have hS'_sum : (S'.card : ℝ) =
        (S.card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h +
        (∑ j : Fin n, (κ j : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) := by
      have hnat : S'.card = S.card * aR * q ^ h + (∑ j : Fin n, κ j) * bR * q ^ (h - 1) := by
        rw [← sum_card_heightFibre S' n hS'_lt, ← Fin.sum_univ_eq_sum_range (fun j => (heightFibre S' j).card) n]
        have heq : ∑ j : Fin n, (heightFibre S' j.1).card =
            ∑ j : Fin n, ((heightFibre S j.1).card * aR * q ^ h + κ j * bR * q ^ (h - 1)) :=
          Finset.sum_congr rfl (fun j _ => hfibre_S' j)
        rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [Fin.sum_univ_eq_sum_range (fun j => (heightFibre S j).card) n, sum_card_heightFibre S n hS_lt]
      exact_mod_cast hnat
    have hsum_κ := sum_partnerKappa_le hν ω m ℓ hℓ1 hℓm1 hU_nn q
    have hq_pow_split : (q : ℝ) ^ h = (q : ℝ) * (q : ℝ) ^ (h - 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [div_le_iff₀ hU'_pos, hS'_sum]
    have h1 : (S.card : ℝ) * (aR : ℝ) * (q : ℝ) ^ h = α * ((S.card : ℝ) / U) * U' := by
      rw [hU'_eq]; dsimp [α]
      have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hsq, hU_pos.ne']
    have h2 : (ω.mass * (U * (q : ℝ)) + (n : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) =
        γ * (ω.mass + (n : ℝ) / (U * (q : ℝ))) * U' := by
      rw [hU'_eq, hq_pow_split]; dsimp [γ]
      have hsq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      field_simp [hsq, hU_pos.ne', hq_ne]
    have hmul_κ : (∑ j : Fin n, (κ j : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) ≤
        (ω.mass * (U * (q : ℝ)) + (n : ℝ)) * (bR : ℝ) * (q : ℝ) ^ (h - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_κ (Nat.cast_nonneg bR)) (by positivity)
    linarith
  · -- (4) Exception fraction bound
    have hden_pos : (0 : ℝ) < (n : ℝ) * (Fintype.card G' : ℝ) := by
      rw [hG'_card]
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      positivity
    have hW_r : (Fintype.card W : ℝ) = (q : ℝ) ^ h * (q : ℝ) ^ h := by
      rw [hW_card, two_mul, pow_add, Nat.cast_mul, Nat.cast_pow]
    have hc_axes : (E_axes.card : ℝ) ≤ (n : ℝ) * (Fintype.card G : ℝ) * (2 * (p0 : ℝ)) * (Fintype.card W : ℝ) := by
      have hnat : E_axes.card ≤ n * Fintype.card G * (2 * p0) * Fintype.card W := by
        calc E_axes.card
            ≤ ((Finset.range n ×ˢ (Finset.univ : Finset G)) ×ˢ (RP.Axes ×ˢ (Finset.univ : Finset W))).card :=
              Finset.card_image_le
          _ = n * Fintype.card G * (RP.Axes.card * Fintype.card W) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_product,
                  Finset.card_range, Finset.card_univ, Finset.card_univ]
          _ = n * Fintype.card G * RP.Axes.card * Fintype.card W := by ring
          _ ≤ n * Fintype.card G * (2 * p0) * Fintype.card W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ RP.hAxes_card)
      exact_mod_cast hnat
    have hc_zero : (E_zero.card : ℝ) ≤ (Fintype.card G : ℝ) * M * (Fintype.card W : ℝ) := by
      have hnat : E_zero.card ≤ Fintype.card G * Fintype.card (RuzsaGroup p0) * Fintype.card W := by
        calc E_zero.card
            ≤ ((({0} : Finset ℕ) ×ˢ (Finset.univ : Finset G)) ×ˢ ((Finset.univ : Finset (RuzsaGroup p0)) ×ˢ (Finset.univ : Finset W))).card :=
              Finset.card_image_le
          _ = 1 * Fintype.card G * (Fintype.card (RuzsaGroup p0) * Fintype.card W) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_product,
                  Finset.card_singleton, Finset.card_univ, Finset.card_univ, Finset.card_univ]
          _ = Fintype.card G * Fintype.card (RuzsaGroup p0) * Fintype.card W := by ring
      have hr : (E_zero.card : ℝ) ≤ (Fintype.card G : ℝ) * (Fintype.card (RuzsaGroup p0) : ℝ) * (Fintype.card W : ℝ) := by
        exact_mod_cast hnat
      rwa [hM_card] at hr
    have hc_BB : (E_BB.card : ℝ) ≤ (n : ℝ) * (Fintype.card G : ℝ) * ((bR : ℝ) * (bR : ℝ)) * (Fintype.card W : ℝ) := by
      have hnat : E_BB.card ≤ n * Fintype.card G * (bR * bR) * Fintype.card W := by
        calc E_BB.card
            ≤ ((Finset.range n ×ˢ (Finset.univ : Finset G)) ×ˢ (RP.R_BB ×ˢ (Finset.univ : Finset W))).card :=
              Finset.card_image_le
          _ = n * Fintype.card G * (RP.R_BB.card * Fintype.card W) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_product,
                  Finset.card_range, Finset.card_univ, Finset.card_univ]
          _ = n * Fintype.card G * RP.R_BB.card * Fintype.card W := by ring
          _ ≤ n * Fintype.card G * (bR * bR) * Fintype.card W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ RP.hR_BB_card)
      exact_mod_cast hnat
    have hc_AA : (E_AA.card : ℝ) ≤ (E.card : ℝ) * ((aR : ℝ) * (aR : ℝ)) * (Fintype.card W : ℝ) := by
      have hnat : E_AA.card ≤ E.card * (aR * aR) * Fintype.card W := by
        calc E_AA.card
            ≤ (E ×ˢ (RP.R_AA ×ˢ (Finset.univ : Finset W))).card := Finset.card_image_le
          _ = E.card * (RP.R_AA.card * Fintype.card W) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_univ]
          _ = E.card * RP.R_AA.card * Fintype.card W := by ring
          _ ≤ E.card * (aR * aR) * Fintype.card W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ RP.hR_AA_card)
      exact_mod_cast hnat
    have hc_cross : (E_cross.card : ℝ) ≤
        ((2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ))) *
          (2 * (aR : ℝ) * (bR : ℝ)) * (Fintype.card W : ℝ) := by
      have hnat : E_cross.card ≤
          (NonRegD.card * Fintype.card G + Efail.card) * (2 * aR * bR) * Fintype.card W := by
        have hBA_AB : (RP.R_BA ∪ RP.R_AB).card ≤ 2 * aR * bR := by
          calc (RP.R_BA ∪ RP.R_AB).card ≤ RP.R_BA.card + RP.R_AB.card := Finset.card_union_le _ _
            _ ≤ aR * bR + aR * bR := Nat.add_le_add RP.hR_BA_card RP.hR_AB_card
            _ = 2 * aR * bR := by ring
        have hleft_c : ((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail).card ≤
            NonRegD.card * Fintype.card G + Efail.card := by
          calc ((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail).card
              ≤ (NonRegD ×ˢ (Finset.univ : Finset G)).card + Efail.card := Finset.card_union_le _ _
            _ = NonRegD.card * Fintype.card G + Efail.card := by rw [Finset.card_product, Finset.card_univ]
        calc E_cross.card
            ≤ (((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail) ×ˢ ((RP.R_BA ∪ RP.R_AB) ×ˢ (Finset.univ : Finset W))).card :=
              Finset.card_image_le
          _ = ((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail).card * ((RP.R_BA ∪ RP.R_AB).card * Fintype.card W) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_univ]
          _ = ((NonRegD ×ˢ (Finset.univ : Finset G)) ∪ Efail).card * (RP.R_BA ∪ RP.R_AB).card * Fintype.card W := by ring
          _ ≤ (NonRegD.card * Fintype.card G + Efail.card) * (2 * aR * bR) * Fintype.card W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hleft_c hBA_AB)
      have hNonReg_r : (NonRegD.card : ℝ) * (Fintype.card G : ℝ) ≤
          (2 * (ℓ : ℝ) / (m : ℝ)) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
        have h1 : (NonRegD.card : ℝ) ≤ 2 * (ν : ℝ) * (ℓ : ℝ) := by
          exact_mod_cast card_nonRegular_le ν m ℓ hν hℓ1 hℓm1
        have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn_eq : (n : ℝ) = (ν : ℝ) * (m : ℝ) := by exact_mod_cast rfl
        have heq : (2 * (ℓ : ℝ) / (m : ℝ)) * ((n : ℝ) * (Fintype.card G : ℝ)) =
            2 * (ν : ℝ) * (ℓ : ℝ) * (Fintype.card G : ℝ) := by
          rw [hn_eq]; field_simp [hm_r]
        rw [heq]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hsum_lr : (NonRegD.card : ℝ) * (Fintype.card G : ℝ) + (Efail.card : ℝ) ≤
          (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ)) := by
        linarith [hY0_fail]
      have hnat_r : (E_cross.card : ℝ) ≤
          ((NonRegD.card : ℝ) * (Fintype.card G : ℝ) + (Efail.card : ℝ)) *
            (2 * (aR : ℝ) * (bR : ℝ)) * (Fintype.card W : ℝ) := by
        exact_mod_cast hnat
      exact hnat_r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_lr (by positivity)) (Nat.cast_nonneg _))
    have hc_E' : (E'.card : ℝ) ≤
        (E_axes.card : ℝ) + (E_zero.card : ℝ) + (E_BB.card : ℝ) + (E_AA.card : ℝ) + (E_cross.card : ℝ) := by
      have hnat : E'.card ≤ E_axes.card + (E_zero.card + (E_BB.card + (E_AA.card + E_cross.card))) := by
        dsimp [E']
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)
      have hr : (E'.card : ℝ) ≤
          (E_axes.card : ℝ) + ((E_zero.card : ℝ) + ((E_BB.card : ℝ) + ((E_AA.card : ℝ) + (E_cross.card : ℝ)))) := by
        exact_mod_cast hnat
      linarith
    rw [div_le_iff₀ hden_pos]
    have hden_eq : (n : ℝ) * (Fintype.card G' : ℝ) =
        (n : ℝ) * (Fintype.card G : ℝ) * M * (Fintype.card W : ℝ) := by
      rw [hG'_card, hW_r]; ring
    have hα2 : α ^ 2 = ((aR : ℝ) * (aR : ℝ)) / M := by
      dsimp [α]; rw [div_pow, Real.sq_sqrt hM_pos.le, sq]
    have hγ2 : γ ^ 2 = ((bR : ℝ) * (bR : ℝ)) / M := by
      dsimp [γ]; rw [div_pow, Real.sq_sqrt hM_pos.le, sq]
    have h2αγ : 2 * α * γ = (2 * (aR : ℝ) * (bR : ℝ)) / M := by
      dsimp [α, γ]
      have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_pos.le
      calc 2 * ((aR : ℝ) / Real.sqrt M) * ((bR : ℝ) / Real.sqrt M)
          = (2 * (aR : ℝ) * (bR : ℝ)) / (Real.sqrt M * Real.sqrt M) := by ring
        _ = (2 * (aR : ℝ) * (bR : ℝ)) / M := by rw [hsq]
    have hp0_ne : (p0 : ℝ) ≠ 0 := by positivity
    have hp01_ne : ((p0 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
    have h_axes_eq : (2 / ((p0 - 1 : ℕ) : ℝ)) * ((n : ℝ) * (Fintype.card G' : ℝ)) =
        (n : ℝ) * (Fintype.card G : ℝ) * (2 * (p0 : ℝ)) * (Fintype.card W : ℝ) := by
      rw [hden_eq]; dsimp [M]; field_simp [hp01_ne]
    have h_zero_eq : (1 / (n : ℝ)) * ((n : ℝ) * (Fintype.card G' : ℝ)) =
        (Fintype.card G : ℝ) * M * (Fintype.card W : ℝ) := by
      rw [hden_eq]; field_simp [hn_ne]
    have h_BB_eq : γ ^ 2 * ((n : ℝ) * (Fintype.card G' : ℝ)) =
        (n : ℝ) * (Fintype.card G : ℝ) * ((bR : ℝ) * (bR : ℝ)) * (Fintype.card W : ℝ) := by
      rw [hden_eq, hγ2]; field_simp [hM_ne]
    have h_AA_eq : α ^ 2 * ((E.card : ℝ) / ((n : ℝ) * (Fintype.card G : ℝ))) * ((n : ℝ) * (Fintype.card G' : ℝ)) =
        (E.card : ℝ) * ((aR : ℝ) * (aR : ℝ)) * (Fintype.card W : ℝ) := by
      rw [hden_eq, hα2]; field_simp [hM_ne, hn_ne, hG_ne]
    have h_cross_eq : (2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ)))) * ((n : ℝ) * (Fintype.card G' : ℝ)) =
        ((2 * (ℓ : ℝ) / (m : ℝ) + 8 / (ε ^ 2 * (q : ℝ))) * ((n : ℝ) * (Fintype.card G : ℝ))) *
          (2 * (aR : ℝ) * (bR : ℝ)) * (Fintype.card W : ℝ) := by
      rw [hden_eq, h2αγ]; field_simp [hM_ne]
    linarith

end AutocorrRulers.SplitStep
