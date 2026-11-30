import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecificLimits.Basic
import AutocorrRulers.CarryFolding
import AutocorrRulers.Patching
import AutocorrRulers.RuzsaSplit
import AutocorrRulers.Profile
import AutocorrRulers.SplitStep

/-!
# Infinitesimal Ruzsa-Split Tower and Continuous Autocorrelation Reduction

Iterates `SplitStep.ruzsa_split_step` starting from the universal double-fibre parabola seed
`Profile.double_fibre_seed` (`k = 0`), performs a single bootstrap step (`k = 0 → 1`) reaching
domination `b.le β₁`, and then `K` steady-state steps (`k = 1 → K + 1`) with constant partner
`ω = (1 + εb) • b`, keeping `b.le β_k` invariant while driving both the normalized size overhead
and the exceptional fraction arbitrarily close to `0`.

Folding the resulting product of cyclic groups (`ZMod P`, `RuzsaGroup p0`, `Fin (2*h) → ZMod q`)
down to `Finset ℕ` via `IsFoldable` and patching exceptions via `Patching.patch_exceptional_distances`
yields the **General Autocorrelation Reduction Theorem** (`erdos_170_autocorrelation_bound`):
for **every** `ν ≥ 2` and **every** nonnegative height profile `b : HeightProfile ν` with
`CPlus b b i e ≥ 1` for all `i < ν, e ∈ {0, 1}`, we have
`liminf_{N → ∞} M(N)² / N ≤ |b|²` (for arbitrarily large `N > L`).
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.CarryFolding AutocorrRulers.Patching
open AutocorrRulers.RuzsaSplit AutocorrRulers.Profile AutocorrRulers.Profile.HeightProfile
open AutocorrRulers.SplitStep

namespace AutocorrRulers.Tower

/-- Transport a labeled mark set `(S, E)` along an additive group equivalence `e : G1 ≃+ G2`. -/
private lemma transport_labeled_equiv
    {G1 G2 : Type*} [AddCommGroup G1] [Fintype G1] [DecidableEq G1]
    [AddCommGroup G2] [Fintype G2] [DecidableEq G2]
    (e : G1 ≃+ G2) (n : ℕ) (S E : Finset (ℕ × G1))
    (hS_lt : ∀ x ∈ S, x.1 < n)
    (hE_cov : ∀ d < n, ∀ g : G1, (d, g) ∉ E → IsMeasured S d g) :
    ∃ (S' E' : Finset (ℕ × G2)),
      (∀ x ∈ S', x.1 < n) ∧
      (∀ d < n, ∀ g : G2, (d, g) ∉ E' → IsMeasured S' d g) ∧
      S'.card = S.card ∧
      E'.card = E.card ∧
      Fintype.card G2 = Fintype.card G1 := by
  let f : ℕ × G1 → ℕ × G2 := fun p => (p.1, e p.2)
  have hf_inj : Function.Injective f := fun ⟨a1, g1⟩ ⟨a2, g2⟩ hEq => by
    simp only [f, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (e.injective hEq.2)
  refine ⟨S.image f, E.image f, ?_, ?_,
    Finset.card_image_of_injective _ hf_inj,
    Finset.card_image_of_injective _ hf_inj,
    (Fintype.card_congr e.toEquiv).symm⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hS_lt p hp
  · intro d hd g hnotE'
    have hnotE : (d, e.symm g) ∉ E := by
      intro hmem
      apply hnotE'
      exact Finset.mem_image.mpr ⟨(d, e.symm g), hmem, by simp [f]⟩
    obtain ⟨x1, hx1, x2, hx2, h1, h2⟩ := hE_cov d hd (e.symm g) hnotE
    refine ⟨f x1, Finset.mem_image_of_mem f hx1, f x2, Finset.mem_image_of_mem f hx2, h1, ?_⟩
    change e x1.2 - e x2.2 = g
    rw [← map_sub, h2, e.apply_symm_apply]

/-- Additive equivalence peeling off coordinate `0` of `Fin (m + 1) → ZMod q`. -/
private def peelVecEquiv (G' : Type*) [AddCommGroup G'] (m q : ℕ) :
    G' × (Fin (m + 1) → ZMod q) ≃+ (G' × (Fin m → ZMod q)) × ZMod q where
  toFun p := ((p.1, fun i => p.2 i.succ), p.2 0)
  invFun p := (p.1.1, Fin.cons p.2 p.1.2)
  left_inv p := Prod.ext rfl (funext fun i => Fin.cases (by simp) (fun j => by simp) i)
  right_inv p := by
    ext
    · rfl
    · simp
    · simp
  map_add' _ _ := by ext <;> rfl

/-- A finite abelian group `G` is foldable if every labeled set `(S, E)` in `[n] × G` (`n ≥ 2`)
can be folded down to an unlabeled set `(S', E')` in `[n']` (`n' ≥ n`) with arbitrarily small
overhead `ξ > 0` plus `2 / n`. -/
def IsFoldable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S E : Finset (ℕ × G)),
    (∀ x ∈ S, x.1 < n) →
    (∀ d < n, ∀ g : G, (d, g) ∉ E → IsMeasured S d g) →
    ∀ (ξ : ℝ), 0 < ξ →
    ∃ (n' : ℕ) (S' E' : Finset ℕ),
      n ≤ n' ∧
      (∀ x ∈ S', x < n') ∧
      (∀ d < n', d ∉ E' → ∃ x ∈ S', ∃ y ∈ S', y + d = x) ∧
      ((S'.card : ℝ) / Real.sqrt (n' : ℝ) ≤
        (1 + ξ) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card G : ℝ)))) ∧
      ((E'.card : ℝ) / (n' : ℝ) ≤
        (E.card : ℝ) / ((n : ℝ) * (Fintype.card G : ℝ)) + ξ + 2 / (n : ℝ))

private lemma isFoldable_equiv
    {G1 G2 : Type} [AddCommGroup G1] [Fintype G1] [DecidableEq G1]
    [AddCommGroup G2] [Fintype G2] [DecidableEq G2]
    (e : G1 ≃+ G2) (h2 : IsFoldable G2) : IsFoldable G1 := by
  intro n hn S E hS_lt hE_cov ξ hξ
  obtain ⟨S2, E2, hS2_lt, hE2_cov, hSc, hEc, hGc⟩ :=
    transport_labeled_equiv e n S E hS_lt hE_cov
  obtain ⟨n', S', E', hn', hS'_lt, hE'_cov, hσ, hδ⟩ :=
    h2 n hn S2 E2 hS2_lt hE2_cov ξ hξ
  refine ⟨n', S', E', hn', hS'_lt, hE'_cov, ?_, ?_⟩
  · rwa [hSc, hGc] at hσ
  · rwa [hEc, hGc] at hδ

private lemma isFoldable_zmod (P : ℕ) [NeZero P] (hP : 2 ≤ P) : IsFoldable (ZMod P) := by
  intro n hn S E hS_lt hE_cov ξ hξ
  let eUnit : ZMod P ≃+ Unit × ZMod P :=
    { toFun := fun a => ((), a)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Su, Eu, hSu_lt, hEu_cov, hSuc, hEuc, hGuc⟩ :=
    transport_labeled_equiv eUnit n S E hS_lt hE_cov
  obtain ⟨n', S1, E1, hn'_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
    fold_cyclic_coord n P hn hP Su hSu_lt Eu
      (fun d hd g s hnot => hEu_cov d hd (g, s) hnot) ξ hξ
  let S' : Finset ℕ := S1.image Prod.fst
  let E' : Finset ℕ := E1.image Prod.fst
  have hfst_inj : Function.Injective (Prod.fst : ℕ × Unit → ℕ) :=
    fun ⟨a1, ⟨⟩⟩ ⟨a2, ⟨⟩⟩ hEq => Prod.ext hEq rfl
  have hS'_card : S'.card = S1.card := Finset.card_image_of_injective _ hfst_inj
  have hE'_card : E'.card = E1.card := Finset.card_image_of_injective _ hfst_inj
  refine ⟨n', S', E', by omega, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hx
    exact hS1_lt p0 hp0
  · intro d hd hnotE'
    have hnotE1 : (d, ()) ∉ E1 := fun hm =>
      hnotE' (Finset.mem_image.mpr ⟨(d, ()), hm, rfl⟩)
    obtain ⟨x1, hx1, x2, hx2, hdiff, _⟩ := hE1_cov d hd () hnotE1
    exact ⟨x1.1, Finset.mem_image_of_mem _ hx1, x2.1, Finset.mem_image_of_mem _ hx2, hdiff⟩
  · rw [hS'_card]
    simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hσ1
    rwa [hSuc, hGuc] at hσ1
  · rw [hE'_card]
    simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hδ1
    rw [hEuc, hGuc] at hδ1
    have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h2n : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
    linarith

private lemma isFoldable_prod_zmod
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : IsFoldable G) (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    IsFoldable (G × ZMod r) := by
  intro n hn S E hS_lt hE_cov ξ hξ
  let η : ℝ := min (ξ / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le1 : η ≤ ξ / 4 := min_le_left _ _
  have hη_le2 : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨n1, S1, E1, hn1_ge, hS1_lt, hE1_cov, hσ1, hδ1⟩ :=
    fold_cyclic_coord n r hn hr S hS_lt E
      (fun d hd g s hnot => hE_cov d hd (g, s) hnot) η hη_pos
  have hn1_ge2 : 2 ≤ n1 := by omega
  obtain ⟨n', S', E', hn'_ge, hS'_lt, hE'_cov, hσ', hδ'⟩ :=
    hG n1 hn1_ge2 S1 E1 hS1_lt hE1_cov η hη_pos
  refine ⟨n', S', E', by omega, hS'_lt, hE'_cov, ?_, ?_⟩
  · have h1η_nn : 0 ≤ 1 + η := by linarith
    have hsq : (1 + η) * (1 + η) ≤ 1 + ξ := by nlinarith
    have hbase_nn : 0 ≤ (S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G × ZMod r) : ℝ)) := by positivity
    calc (S'.card : ℝ) / Real.sqrt (n' : ℝ)
        ≤ (1 + η) * ((S1.card : ℝ) / Real.sqrt ((n1 : ℝ) * (Fintype.card G : ℝ))) := hσ'
      _ ≤ (1 + η) * ((1 + η) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G × ZMod r) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hσ1 h1η_nn
      _ = ((1 + η) * (1 + η)) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G × ZMod r) : ℝ))) := by ring
      _ ≤ (1 + ξ) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G × ZMod r) : ℝ))) :=
          mul_le_mul_of_nonneg_right hsq hbase_nn
  · have hn1_r : 2 * (n : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1_ge
    have hdiv : 2 / (n1 : ℝ) ≤ 2 / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hn1_r
    have hhalf : 2 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    have h2n : 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
    linarith

private lemma isFoldable_prod_vec
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : IsFoldable G) (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∀ m : ℕ, IsFoldable (G × (Fin m → ZMod q)) := by
  intro m
  induction m with
  | zero =>
    let e0 : G × (Fin 0 → ZMod q) ≃+ G :=
      { toFun := Prod.fst
        invFun := fun g => (g, Fin.elim0)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact isFoldable_equiv e0 hG
  | succ m ih =>
    exact isFoldable_equiv (peelVecEquiv G m q) (isFoldable_prod_zmod ih q hq)

private lemma isFoldable_step
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : IsFoldable G) (p0 : ℕ) [NeZero p0] [NeZero (p0 - 1)] (hp0 : 5 ≤ p0)
    (h q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    IsFoldable (G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q)) := by
  let e : G × RuzsaGroup p0 × (Fin (2 * h) → ZMod q) ≃+
      ((G × ZMod (p0 - 1)) × ZMod p0) × (Fin (2 * h) → ZMod q) :=
    { toFun := fun ⟨g, ⟨a, b⟩, v⟩ => (((g, a), b), v)
      invFun := fun ⟨⟨⟨g, a⟩, b⟩, v⟩ => (g, (a, b), v)
      left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }
  have h1 : IsFoldable (G × ZMod (p0 - 1)) := isFoldable_prod_zmod hG (p0 - 1) (by omega)
  have h2 : IsFoldable ((G × ZMod (p0 - 1)) × ZMod p0) := isFoldable_prod_zmod h1 p0 (by omega)
  exact isFoldable_equiv e (isFoldable_prod_vec h2 q hq (2 * h))

/-- Profile coordinatewise dominance helper: `((β.smul α).add (ω.smul γ))` dominates `b`
whenever `b.le β`, `ω = b.smul (1 + εb)`, and `1 ≤ α + γ * (1 + εb)`. -/
private lemma profile_step_dom
    {ν : ℕ} {b β : HeightProfile ν} (hdom : b.le β)
    {α γ εb : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hεb : 0 ≤ εb)
    (hge1 : 1 ≤ α + γ * (1 + εb)) :
    b.le ((β.smul α hα).add ((b.smul (1 + εb) (by linarith)).smul γ hγ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    change b.bins a ≤ α * β.bins a + γ * ((1 + εb) * b.bins a)
    have h1 : α * b.bins a ≤ α * β.bins a := mul_le_mul_of_nonneg_left (hdom.1 a) hα
    have h2 : b.bins a ≤ (α + γ * (1 + εb)) * b.bins a := by
      have := mul_le_mul_of_nonneg_right hge1 (b.hbins a)
      simpa using this
    linarith
  · change b.atomL ≤ α * β.atomL + γ * ((1 + εb) * b.atomL)
    have h1 : α * b.atomL ≤ α * β.atomL := mul_le_mul_of_nonneg_left hdom.2.1 hα
    have h2 : b.atomL ≤ (α + γ * (1 + εb)) * b.atomL := by
      have := mul_le_mul_of_nonneg_right hge1 b.hatomL
      simpa using this
    linarith
  · change b.atomR ≤ α * β.atomR + γ * ((1 + εb) * b.atomR)
    have h1 : α * b.atomR ≤ α * β.atomR := mul_le_mul_of_nonneg_left hdom.2.2 hα
    have h2 : b.atomR ≤ (α + γ * (1 + εb)) * b.atomR := by
      have := mul_le_mul_of_nonneg_right hge1 b.hatomR
      simpa using this
    linarith

set_option maxHeartbeats 1200000 in
/-- Steady-state `k`-step induction starting from the bootstrap state (`β₁ ≥ b`, `σ₁`, `δ₁ ≤ 1`). -/
private theorem steady_state_tower
    {ν : ℕ} (hν : 2 ≤ ν) (b : HeightProfile ν)
    (hb : ∀ i : Fin ν, ∀ e : Fin 2, 1 ≤ CPlus b b i e)
    (m ℓ P : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : 2 * ℓ ≤ m) (hP4 : 4 ≤ P)
    (hn_le : ν * m ≤ 4 * P)
    (p0 : ℕ) [Fact p0.Prime] [NeZero (p0 - 1)] (hp0 : 5 ≤ p0)
    (aR bR : ℕ) (hsum : aR + bR = p0 - 1) (hbR1 : 1 ≤ bR)
    (q : ℕ) [Fact q.Prime]
    (εb : ℝ) (hεb0 : 0 < εb) (hεb1 : εb ≤ 1)
    (h1_le : 1 ≤ ((aR : ℝ) / Real.sqrt ((p0 : ℝ) * ((p0 - 1 : ℕ) : ℝ))) +
      ((bR : ℝ) / Real.sqrt ((p0 : ℝ) * ((p0 - 1 : ℕ) : ℝ))) * (1 + εb))
    (hℓ_big : 4 * ((1 + εb) * b.mass + 1) * (q : ℝ) ≤ (ℓ : ℝ))
    (hgood_pos : 2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)) < 1)
    (σ1 : ℝ) (_hσ1_nn : 0 ≤ σ1)
    (hbase : ∃ (G1 : Type) (_ : AddCommGroup G1) (_ : Fintype G1) (_ : DecidableEq G1)
        (S1 E1 : Finset (ℕ × G1)) (β1 : HeightProfile ν),
        IsFoldable G1 ∧
        P ≤ Fintype.card G1 ∧
        (∀ p ∈ S1, p.1 < ν * m) ∧
        (∀ d < ν * m, ∀ g : G1, (d, g) ∉ E1 → IsMeasured S1 d g) ∧
        b.le β1 ∧
        Dominates S1 β1 m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ))) ∧
        ((S1.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ)) ≤ σ1)) :
    let M : ℝ := (p0 : ℝ) * ((p0 - 1 : ℕ) : ℝ)
    let α : ℝ := (aR : ℝ) / Real.sqrt M
    let γ : ℝ := (bR : ℝ) / Real.sqrt M
    let Estep : ℝ := γ ^ 2 + 2 / ((p0 - 1 : ℕ) : ℝ) + 1 / ((ν * m : ℕ) : ℝ) +
      2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))
    ∀ k : ℕ,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
        (S E : Finset (ℕ × G)) (β : HeightProfile ν),
        IsFoldable G ∧
        P ≤ Fintype.card G ∧
        (∀ p ∈ S, p.1 < ν * m) ∧
        (∀ d < ν * m, ∀ g : G, (d, g) ∉ E → IsMeasured S d g) ∧
        b.le β ∧
        Dominates S β m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ))) ∧
        ((S.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ)) ≤
          α ^ k * σ1 + ((1 + εb) * b.mass + 2 / (q : ℝ))) ∧
        ((E.card : ℝ) / (((ν * m : ℕ) : ℝ) * (Fintype.card G : ℝ)) ≤
          (α ^ 2) ^ k + Estep / (1 - α ^ 2)) := by
  intro M α γ Estep k
  haveI : NeZero p0 := ⟨by omega⟩
  have hq_ge2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hM_pos : 0 < M := by
    dsimp [M]
    have h1 : (0 : ℝ) < (p0 : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((p0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos h1 h2
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hα_add_γ_lt : α + γ < 1 := by
    dsimp [α, γ]
    rw [← add_div, div_lt_one (Real.sqrt_pos.mpr hM_pos)]
    have hsum_r : (aR : ℝ) + (bR : ℝ) = ((p0 - 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    rw [hsum_r]
    have hsq : ((p0 - 1 : ℕ) : ℝ) ^ 2 < M := by
      dsimp [M]
      have h1 : ((p0 - 1 : ℕ) : ℝ) < (p0 : ℝ) := by
        have : p0 - 1 < p0 := by omega
        exact_mod_cast this
      have h2 : (0 : ℝ) < ((p0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    calc ((p0 - 1 : ℕ) : ℝ) = Real.sqrt (((p0 - 1 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ < Real.sqrt M := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hα_lt1 : α < 1 := by linarith
  have h1_sub_α2_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hEstep_nn : 0 ≤ Estep := by
    dsimp [Estep]
    have h1 : 0 ≤ γ ^ 2 := sq_nonneg γ
    have h2 : 0 ≤ 2 / ((p0 - 1 : ℕ) : ℝ) := by positivity
    have h3 : 0 ≤ 1 / ((ν * m : ℕ) : ℝ) := by positivity
    have h4 : 0 ≤ 2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ))) := by positivity
    linarith
  induction k with
  | zero =>
    obtain ⟨G1, hAG1, hFT1, hDE1, S1, E1, β1, hF1, hP1, hS1_lt, hE1_cov, hle1, hDom1, hσ1⟩ := hbase
    let E1' : Finset (ℕ × G1) := E1.filter (fun p => p.1 < ν * m)
    have hE1'_cov : ∀ d < ν * m, ∀ g : G1, (d, g) ∉ E1' → IsMeasured S1 d g := by
      intro d hd g hnot
      apply hE1_cov d hd g
      intro hmem; exact hnot (Finset.mem_filter.mpr ⟨hmem, hd⟩)
    have hE1'_card : (E1'.card : ℝ) / (((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ)) ≤ 1 := by
      have hsub : E1' ⊆ Finset.range (ν * m) ×ˢ (Finset.univ : Finset G1) := by
        intro p hp
        simp only [E1', Finset.mem_filter] at hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2, Finset.mem_univ p.2⟩
      have hcle : E1'.card ≤ (ν * m) * Fintype.card G1 := by
        calc E1'.card ≤ (Finset.range (ν * m) ×ˢ (Finset.univ : Finset G1)).card := Finset.card_le_card hsub
          _ = (ν * m) * Fintype.card G1 := by rw [Finset.card_product, Finset.card_range, Finset.card_univ]
      have hpos : (0 : ℝ) < ((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ) := by
        have hm_pos : 0 < m := by omega
        have hn_pos : 0 < ν * m := Nat.mul_pos (by omega) hm_pos
        have hG_pos : 0 < Fintype.card G1 := by omega
        positivity
      rw [div_le_one hpos]
      exact_mod_cast hcle
    refine ⟨G1, hAG1, hFT1, hDE1, S1, E1', β1, hF1, hP1, hS1_lt, hE1'_cov, hle1, hDom1, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      have hnn : 0 ≤ (1 + εb) * b.mass + 2 / (q : ℝ) := by
        have := b.mass_nonneg; positivity
      linarith
    · simp only [pow_zero]
      have hnn : 0 ≤ Estep / (1 - α ^ 2) := div_nonneg hEstep_nn h1_sub_α2_pos.le
      linarith
  | succ k ih =>
    obtain ⟨Gk, hAGk, hFTk, hDEk, Sk, Ek, βk, hFk, hPk, hSk_lt, hEk_cov, hlek, hDomk, hσk, hδk⟩ := ih
    let ω : HeightProfile ν := b.smul (1 + εb) (by linarith)
    have hCPlus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + εb ≤ CPlus βk ω i e := by
      intro i e
      calc 1 + εb = (1 + εb) * 1 := (mul_one _).symm
        _ ≤ (1 + εb) * CPlus b b i e := mul_le_mul_of_nonneg_left (hb i e) (by linarith)
        _ = CPlus b ω i e := (CPlus_smul_right (1 + εb) (by linarith) b b i e).symm
        _ ≤ CPlus βk ω i e := CPlus_mono_left hlek i e
    have hCMinus : ∀ i : Fin ν, ∀ e : Fin 2, 1 + εb ≤ CMinus βk ω i e := by
      intro i e
      calc 1 + εb = (1 + εb) * 1 := (mul_one _).symm
        _ ≤ (1 + εb) * CPlus b b i e := mul_le_mul_of_nonneg_left (hb i e) (by linarith)
        _ = CPlus ω b i e := (CPlus_smul_left (1 + εb) (by linarith) b b i e).symm
        _ ≤ CPlus ω βk i e := CPlus_mono_right hlek i e
    have hGk_pos : 0 < Fintype.card Gk := by omega
    have hU_le : Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) ≤ 2 * (Fintype.card Gk : ℝ) := by
      have hle4 : ((ν * m : ℕ) : ℝ) ≤ 4 * (Fintype.card Gk : ℝ) := by
        have : ν * m ≤ 4 * Fintype.card Gk := by omega
        exact_mod_cast this
      calc Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ))
          ≤ Real.sqrt ((4 * (Fintype.card Gk : ℝ)) * (Fintype.card Gk : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle4 (Nat.cast_nonneg _))
        _ = Real.sqrt ((2 * (Fintype.card Gk : ℝ)) * (2 * (Fintype.card Gk : ℝ))) := by congr 1; ring
        _ = 2 * (Fintype.card Gk : ℝ) := Real.sqrt_mul_self (by positivity)
    have hκ_bound : ω.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ) / (ℓ : ℝ) + 1 ≤
        (Fintype.card Gk : ℝ) := by
      have hωm : ω.mass = (1 + εb) * b.mass := HeightProfile.mass_smul (1 + εb) (by linarith) b
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hGk_ge4 : (4 : ℝ) ≤ (Fintype.card Gk : ℝ) := by exact_mod_cast (show 4 ≤ Fintype.card Gk by omega)
      have h1 : ω.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ) ≤
          (Fintype.card Gk : ℝ) / 2 * (ℓ : ℝ) := by
        have ha : ω.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ) ≤
            ω.mass * (2 * (Fintype.card Gk : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le ω.mass_nonneg) (Nat.cast_nonneg q)
        have hb' : ω.mass * (2 * (Fintype.card Gk : ℝ)) * (q : ℝ) ≤
            (Fintype.card Gk : ℝ) / 2 * (4 * ((1 + εb) * b.mass + 1) * (q : ℝ)) := by
          rw [hωm]
          have : 0 ≤ (Fintype.card Gk : ℝ) * (q : ℝ) := by positivity
          nlinarith
        have hc : (Fintype.card Gk : ℝ) / 2 * (4 * ((1 + εb) * b.mass + 1) * (q : ℝ)) ≤
            (Fintype.card Gk : ℝ) / 2 * (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left hℓ_big (by positivity)
        linarith
      have hdiv : ω.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ) / (ℓ : ℝ) ≤
          (Fintype.card Gk : ℝ) / 2 := (div_le_iff₀ hℓ_pos).mpr h1
      linarith
    obtain ⟨h, S', E', hh1, hS'_lt, hE'_cov, hDom', hσ', hδ'⟩ :=
      ruzsa_split_step hGk_pos hν m ℓ hℓ1 hℓm Sk Ek hSk_lt hEk_cov βk ω hDomk
        p0 hp0 aR bR hsum q εb hεb0 hεb1 hCPlus hCMinus hκ_bound hgood_pos
    refine ⟨Gk × RuzsaGroup p0 × (Fin (2 * h) → ZMod q), inferInstance, inferInstance, inferInstance,
      S', E', (βk.smul α hα_nn).add (ω.smul γ hγ_nn),
      isFoldable_step hFk p0 hp0 h q hq_ge2, ?_, hS'_lt, hE'_cov,
      profile_step_dom hlek hα_nn hγ_nn hεb0.le h1_le, hDom', ?_, ?_⟩
    · -- `P ≤ Fintype.card G'`
      rw [Fintype.card_prod, Fintype.card_prod]
      have hH_pos : 1 ≤ Fintype.card (RuzsaGroup p0) := by
        dsimp [RuzsaGroup]; rw [Fintype.card_prod, ZMod.card, ZMod.card]; nlinarith
      have hW_pos : 1 ≤ Fintype.card (Fin (2 * h) → ZMod q) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        exact Nat.one_le_pow _ _ (by omega)
      have hHW : 1 ≤ Fintype.card (RuzsaGroup p0) * Fintype.card (Fin (2 * h) → ZMod q) :=
        Nat.mul_pos hH_pos hW_pos
      calc P ≤ Fintype.card Gk := hPk
        _ = Fintype.card Gk * 1 := (mul_one _).symm
        _ ≤ Fintype.card Gk * (Fintype.card (RuzsaGroup p0) * Fintype.card (Fin (2 * h) → ZMod q)) :=
            Nat.mul_le_mul_left _ hHW
    · -- `σ_{k+1} ≤ α^(k+1) * σ1 + C_σ`
      have hround : ((ν * m : ℕ) : ℝ) / (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ)) ≤
          2 / (q : ℝ) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hU_ge : ((ν * m : ℕ) : ℝ) / 2 ≤ Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) := by
          have hle4 : ((ν * m : ℕ) : ℝ) ≤ 4 * (Fintype.card Gk : ℝ) := by
            have : ν * m ≤ 4 * Fintype.card Gk := by omega
            exact_mod_cast this
          have hsq : (((ν * m : ℕ) : ℝ) / 2) ^ 2 ≤ ((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ) := by nlinarith
          calc ((ν * m : ℕ) : ℝ) / 2
              = Real.sqrt ((((ν * m : ℕ) : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) := Real.sqrt_le_sqrt hsq
        have hU_pos : 0 < Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) := by
          have hm_pos : 0 < m := by omega
          have hn_pos : 0 < ν * m := Nat.mul_pos (by omega) hm_pos
          exact Real.sqrt_pos.mpr (by positivity)
        rw [div_le_div_iff₀ (mul_pos hU_pos hq_pos) hq_pos]
        nlinarith
      have hωm : ω.mass = (1 + εb) * b.mass := HeightProfile.mass_smul (1 + εb) (by linarith) b
      have hCσ_nn : 0 ≤ (1 + εb) * b.mass + 2 / (q : ℝ) := by
        have := b.mass_nonneg; positivity
      have h1 : α * ((Sk.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ))) ≤
          α * (α ^ k * σ1 + ((1 + εb) * b.mass + 2 / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hσk hα_nn
      have h2 : γ * (ω.mass + ((ν * m : ℕ) : ℝ) / (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ)) * (q : ℝ))) ≤
          γ * ((1 + εb) * b.mass + 2 / (q : ℝ)) := by
        rw [hωm]; exact mul_le_mul_of_nonneg_left (by linarith) hγ_nn
      have h3 : (α + γ) * ((1 + εb) * b.mass + 2 / (q : ℝ)) ≤ (1 + εb) * b.mass + 2 / (q : ℝ) := by
        nlinarith
      rw [pow_succ']
      linarith
    · -- `δ_{k+1} ≤ (α²)^(k+1) + Estep / (1 - α²)`
      have h1 : α ^ 2 * ((Ek.card : ℝ) / (((ν * m : ℕ) : ℝ) * (Fintype.card Gk : ℝ))) ≤
          α ^ 2 * ((α ^ 2) ^ k + Estep / (1 - α ^ 2)) :=
        mul_le_mul_of_nonneg_left hδk (sq_nonneg α)
      have hcomb : α ^ 2 * (Estep / (1 - α ^ 2)) + Estep = Estep / (1 - α ^ 2) := by
        have hne : 1 - α ^ 2 ≠ 0 := h1_sub_α2_pos.ne'
        field_simp [hne]; ring
      rw [pow_succ']
      linarith

set_option maxHeartbeats 2500000 in
/-- **General Autocorrelation Reduction Theorem for Erdős Problem #170:**
For EVERY `ν ≥ 2`, EVERY nonnegative height profile `b : HeightProfile ν` satisfying
`CPlus b b i e ≥ 1` for all `i < ν, e ∈ {0, 1}`, EVERY `ε > 0`, and EVERY `L : ℕ`,
there exist `N > L` and a complete restricted sparse ruler `A ⊆ {0, …, N}` with
`|A|² / N ≤ |b|² + ε`. -/
theorem erdos_170_autocorrelation_bound
    {ν : ℕ} (hν : 2 ≤ ν) (b : HeightProfile ν)
    (hb : ∀ i : Fin ν, ∀ e : Fin 2, 1 ≤ CPlus b b i e)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧
      ((A.card : ℝ) ^ 2 / (N : ℝ) ≤ b.mass ^ 2 + ε) := by
  -- Step 1: Choose small target errors `δR` (for `R ≤ b.mass + δR`) and `η` (for `σ` and `δ`)
  let δR : ℝ := min 1 (ε / (8 * (b.mass + 1)))
  have hδR_pos : 0 < δR := lt_min one_pos (div_pos hε (by linarith [b.mass_nonneg]))
  have hδR_le1 : δR ≤ 1 := min_le_left _ _
  have hδR_le2 : δR ≤ ε / (8 * (b.mass + 1)) := min_le_right _ _
  -- Target unlabeled exception bound `δ_unlab` so `6 * √(2 * δ_unlab + 1 / n') ≤ δR / 4`
  let δ_tar : ℝ := min (1 / 100) ((δR / 48) ^ 2)
  have hδ_tar_pos : 0 < δ_tar := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  -- Size budget `η_σ := δR / 8`
  let η_σ : ℝ := δR / 8
  have hη_σ_pos : 0 < η_σ := by dsimp [η_σ]; linarith
  -- Steady-state boost `εb` with `εb * b.mass ≤ η_σ / 4` and `εb ≤ 1`
  let εb : ℝ := min 1 (η_σ / (4 * (b.mass + 1)))
  have hεb_pos : 0 < εb := lt_min one_pos (div_pos hη_σ_pos (by linarith [b.mass_nonneg]))
  have hεb_le1 : εb ≤ 1 := min_le_left _ _
  have hεb_mass : εb * b.mass ≤ η_σ / 4 := by
    have h1 : εb ≤ η_σ / (4 * (b.mass + 1)) := min_le_right _ _
    have h2 : εb * (4 * (b.mass + 1)) ≤ η_σ := (le_div_iff₀ (by linarith [b.mass_nonneg])).mp h1
    nlinarith [b.mass_nonneg]
  -- Step 2: Choose split fraction `λ` and large prime `p0`
  let lam : ℝ := min (δ_tar / 20) (1 / 8)
  have hlam_pos : 0 < lam := lt_min (by linarith) (by norm_num)
  have hlam_le1 : lam ≤ δ_tar / 20 := min_le_left _ _
  have hlam_le2 : lam ≤ 1 / 8 := min_le_right _ _
  -- Pick prime `p0` large enough so `bR = ⌈lam * (p0 - 1)⌉` satisfies:
  -- `bR ≥ 1 / εb`, `4 / bR ≤ δ_tar / 10`, `1 / (p0 - 1) ≤ δ_tar / 20`, `2 ≤ aR`, `p0 ≥ 100`
  let p0_min : ℕ := max 100 (Nat.ceil ((max (2 / εb) (40 / δ_tar)) / lam) + Nat.ceil (20 / δ_tar) + 10)
  obtain ⟨p0, hp0_ge, hp0_prime⟩ := Nat.exists_infinite_primes p0_min
  haveI : Fact p0.Prime := ⟨hp0_prime⟩
  have hp0_ge100 : 100 ≤ p0 := le_trans (le_max_left _ _) hp0_ge
  haveI : NeZero p0 := ⟨by omega⟩
  haveI : NeZero (p0 - 1) := ⟨by omega⟩
  let bR : ℕ := Nat.ceil (lam * ((p0 - 1 : ℕ) : ℝ))
  have hbR_ge_lam : lam * ((p0 - 1 : ℕ) : ℝ) ≤ (bR : ℝ) := Nat.le_ceil _
  have hbR_lt : (bR : ℝ) < lam * ((p0 - 1 : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp01_big : (max (2 / εb) (40 / δ_tar)) / lam ≤ ((p0 - 1 : ℕ) : ℝ) := by
    have h1 : Nat.ceil ((max (2 / εb) (40 / δ_tar)) / lam) ≤ p0 - 1 := by
      have : p0_min ≤ p0 := hp0_ge
      dsimp [p0_min] at this
      have := le_trans (le_max_right _ _) this
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hbR_big_max : max (2 / εb) (40 / δ_tar) ≤ (bR : ℝ) := by
    have := mul_le_mul_of_nonneg_left hp01_big hlam_pos.le
    rw [mul_div_cancel₀ _ hlam_pos.ne'] at this
    exact this.trans hbR_ge_lam
  have hbR_ge_invεb : 2 / εb ≤ (bR : ℝ) := (le_max_left _ _).trans hbR_big_max
  have hbR_ge_40δ : 40 / δ_tar ≤ (bR : ℝ) := (le_max_right _ _).trans hbR_big_max
  have hbR1 : 1 ≤ bR := by
    have : (1 : ℝ) < (bR : ℝ) := by
      have h2 : 2 ≤ 2 / εb := by rw [le_div_iff₀ hεb_pos]; linarith
      linarith
    exact_mod_cast this.le
  have hbR_lt_p01 : bR < p0 - 1 := by
    have hlt : (bR : ℝ) < ((p0 - 1 : ℕ) : ℝ) := by
      have hp01_ge10 : (10 : ℝ) ≤ ((p0 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ p0 - 1 by omega)
      nlinarith
    exact_mod_cast hlt
  let aR : ℕ := (p0 - 1) - bR
  have hsum : aR + bR = p0 - 1 := Nat.sub_add_cancel hbR_lt_p01.le
  let M : ℝ := (p0 : ℝ) * ((p0 - 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    dsimp [M]; exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  let α : ℝ := (aR : ℝ) / Real.sqrt M
  let γ : ℝ := (bR : ℝ) / Real.sqrt M
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hγ_pos : 0 < γ := div_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr hM_pos)
  have hsqrtM_lt : Real.sqrt M < (p0 : ℝ) := by
    have hlt : M < (p0 : ℝ) ^ 2 := by
      dsimp [M]
      have h1 : ((p0 - 1 : ℕ) : ℝ) < (p0 : ℝ) := by exact_mod_cast (show p0 - 1 < p0 by omega)
      nlinarith
    calc Real.sqrt M < Real.sqrt ((p0 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hM_pos.le hlt
      _ = (p0 : ℝ) := Real.sqrt_sq (Nat.cast_nonneg p0)
  have hsqrtM_gt : ((p0 - 1 : ℕ) : ℝ) < Real.sqrt M := by
    have hgt : ((p0 - 1 : ℕ) : ℝ) ^ 2 < M := by
      dsimp [M]
      have h1 : ((p0 - 1 : ℕ) : ℝ) < (p0 : ℝ) := by exact_mod_cast (show p0 - 1 < p0 by omega)
      have h2 : (0 : ℝ) < ((p0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    calc ((p0 - 1 : ℕ) : ℝ) = Real.sqrt (((p0 - 1 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ < Real.sqrt M := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  -- Verify `1 ≤ α + γ * (1 + εb)`
  have h1_le : 1 ≤ α + γ * (1 + εb) := by
    dsimp [α, γ]
    have hcomb : (aR : ℝ) / Real.sqrt M + (bR : ℝ) / Real.sqrt M * (1 + εb) =
        (((aR : ℝ) + (bR : ℝ)) + (bR : ℝ) * εb) / Real.sqrt M := by ring
    rw [hcomb, one_le_div (Real.sqrt_pos.mpr hM_pos)]
    have hsum_r : (aR : ℝ) + (bR : ℝ) = ((p0 - 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    have hbR_εb : 2 ≤ (bR : ℝ) * εb := (div_le_iff₀ hεb_pos).mp hbR_ge_invεb
    have hp0_eq : ((p0 - 1 : ℕ) : ℝ) + 1 = (p0 : ℝ) := by exact_mod_cast (show p0 - 1 + 1 = p0 by omega)
    linarith
  -- Verify `α + γ < 1` and `γ < 1 - α`
  have hα_add_γ_lt : α + γ < 1 := by
    dsimp [α, γ]
    rw [← add_div, div_lt_one (Real.sqrt_pos.mpr hM_pos)]
    have hsum_r : (aR : ℝ) + (bR : ℝ) = ((p0 - 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    rw [hsum_r]; exact hsqrtM_gt
  have hα_lt1 : α < 1 := by linarith
  have hγ_le_δ : γ ≤ δ_tar / 10 := by
    have hp01_ge20 : 20 / δ_tar ≤ ((p0 - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (20 / δ_tar) ≤ p0 - 1 := by
        have : p0_min ≤ p0 := hp0_ge
        dsimp [p0_min] at this
        have := le_trans (le_max_right _ _) this
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h1p01 : 1 / ((p0 - 1 : ℕ) : ℝ) ≤ δ_tar / 20 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have := (div_le_iff₀ hδ_tar_pos).mp hp01_ge20
      linarith
    have hγ_le_p01 : γ ≤ (bR : ℝ) / ((p0 - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg bR) (Nat.cast_pos.mpr (by omega)) hsqrtM_gt.le
    have hdiv_lt : (bR : ℝ) / ((p0 - 1 : ℕ) : ℝ) ≤ lam + 1 / ((p0 - 1 : ℕ) : ℝ) := by
      have hp01_pos : (0 : ℝ) < ((p0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hp01_pos]
      have hmul : (lam + 1 / ((p0 - 1 : ℕ) : ℝ)) * ((p0 - 1 : ℕ) : ℝ) = lam * ((p0 - 1 : ℕ) : ℝ) + 1 := by
        field_simp [hp01_pos.ne']
      linarith
    linarith
  have haxes_over : (2 / ((p0 - 1 : ℕ) : ℝ)) / γ ≤ δ_tar / 10 := by
    dsimp [γ]
    have hrew : (2 / ((p0 - 1 : ℕ) : ℝ)) / ((bR : ℝ) / Real.sqrt M) =
        (2 * Real.sqrt M / ((p0 - 1 : ℕ) : ℝ)) / (bR : ℝ) := by
      have h1 : ((p0 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (bR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [h1, h2, h3]
    rw [hrew]
    have hratio : 2 * Real.sqrt M / ((p0 - 1 : ℕ) : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have h2p : (p0 : ℝ) ≤ 2 * ((p0 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show p0 ≤ 2 * (p0 - 1) by omega)
      linarith
    have h4b : 4 / (bR : ℝ) ≤ δ_tar / 10 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have := (div_le_iff₀ hδ_tar_pos).mp hbR_ge_40δ
      linarith
    exact (div_le_div_of_nonneg_right hratio (Nat.cast_nonneg bR)).trans h4b
  -- Step 3: Choose `K : ℕ` so `α^K * (11 + b.mass) ≤ η_σ / 4` and `(α^2)^K ≤ δ_tar / 10`
  let σ1_bound : ℝ := 11 + b.mass
  have hσ1_pos : 0 < σ1_bound := by dsimp [σ1_bound]; linarith [b.mass_nonneg]
  have hK_target_pos : 0 < min (η_σ / (4 * σ1_bound)) (δ_tar / 10) :=
    lt_min (div_pos hη_σ_pos (by positivity)) (by linarith)
  obtain ⟨K, hK_lt⟩ := exists_pow_lt_of_lt_one hK_target_pos hα_lt1
  have hαK_σ : α ^ K * σ1_bound ≤ η_σ / 4 := by
    have h1 : α ^ K ≤ η_σ / (4 * σ1_bound) := hK_lt.le.trans (min_le_left _ _)
    have h2 : α ^ K * (4 * σ1_bound) ≤ η_σ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hα2K_δ : (α ^ 2) ^ K ≤ δ_tar / 10 := by
    have h1 : α ^ K ≤ δ_tar / 10 := hK_lt.le.trans (min_le_right _ _)
    have h2 : (α ^ 2) ^ K ≤ α ^ K := by
      rw [← pow_mul, mul_comm 2 K, pow_mul]
      have hαK_le1 : α ^ K ≤ 1 := pow_le_one₀ hα_nn hα_lt1.le
      have hαK_nn : 0 ≤ α ^ K := pow_nonneg hα_nn K
      nlinarith
    linarith
  -- Step 4: Choose prime `q` large enough
  let q_min : ℕ := max 10 (max (Nat.ceil (80 / (εb ^ 2 * δ_tar))) (Nat.ceil (8 / η_σ)) + 2)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes q_min
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq_ge10 : 10 ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_εb : 8 / (εb ^ 2 * (q : ℝ)) ≤ δ_tar / 10 := by
    have h1 : 80 / (εb ^ 2 * δ_tar) ≤ (q : ℝ) := by
      have hc : Nat.ceil (80 / (εb ^ 2 * δ_tar)) ≤ q := by
        have : q_min ≤ q := hq_ge
        dsimp [q_min] at this
        have h2 := le_trans (le_max_right _ _) this
        have h3 := le_max_left (Nat.ceil (80 / (εb ^ 2 * δ_tar))) (Nat.ceil (8 / η_σ))
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : 80 ≤ (q : ℝ) * (εb ^ 2 * δ_tar) := (div_le_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq_2 : 2 / (q : ℝ) ≤ η_σ / 4 := by
    have h1 : 8 / η_σ ≤ (q : ℝ) := by
      have hc : Nat.ceil (8 / η_σ) ≤ q := by
        have : q_min ≤ q := hq_ge
        dsimp [q_min] at this
        have h2 := le_trans (le_max_right _ _) this
        have h3 := le_max_right (Nat.ceil (80 / (εb ^ 2 * δ_tar))) (Nat.ceil (8 / η_σ))
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : 8 ≤ (q : ℝ) * η_σ := (div_le_iff₀ hη_σ_pos).mp h1
    rw [div_le_iff₀ hq_pos]
    linarith
  -- Step 5: Choose `ℓ : ℕ` large enough for both step 0 (`ω0`) and steady-state (`ω`)
  let W_max : ℝ := max (6 + b.mass / γ) ((1 + εb) * b.mass)
  let ℓ : ℕ := Nat.ceil (4 * (W_max + 1) * (q : ℝ)) + 2
  have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; omega
  have hℓ_big_W : 4 * (W_max + 1) * (q : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : 4 * (W_max + 1) * (q : ℝ) ≤ (Nat.ceil (4 * (W_max + 1) * (q : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * (W_max + 1) * (q : ℝ)) : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 * (W_max + 1) * (q : ℝ)) ≤ ℓ by dsimp [ℓ]; omega)
    linarith
  have hℓ_big_0 : 4 * ((6 + b.mass / γ) + 1) * (q : ℝ) ≤ (ℓ : ℝ) := by
    have : 6 + b.mass / γ ≤ W_max := le_max_left _ _
    nlinarith [hq_pos]
  have hℓ_big_ss : 4 * ((1 + εb) * b.mass + 1) * (q : ℝ) ≤ (ℓ : ℝ) := by
    have : (1 + εb) * b.mass ≤ W_max := le_max_right _ _
    nlinarith [hq_pos]
  -- Step 6: Choose prime `P` large enough
  let P_min : ℕ := max (max 10 (2 * ν))
    (max (ν * (Nat.ceil (20 * (ℓ : ℝ) / δ_tar) + 2 * ℓ + 2))
      (Nat.ceil (10 / (γ * δ_tar)) + Nat.ceil (20 / δ_tar) + 10))
  obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes P_min
  haveI : Fact P.Prime := ⟨hP_prime⟩
  have hP10 : 10 ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP_ge
  have hPν : 2 * ν ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP_ge
  haveI : NeZero P := ⟨by omega⟩
  let m : ℕ := (3 * P + ν - 1) / ν
  let n : ℕ := ν * m
  have hm_ge : (Nat.ceil (20 * (ℓ : ℝ) / δ_tar) + 2 * ℓ + 2) ≤ m := by
    have hP_ge_m : ν * (Nat.ceil (20 * (ℓ : ℝ) / δ_tar) + 2 * ℓ + 2) ≤ P :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP_ge
    have hle3 : ν * (Nat.ceil (20 * (ℓ : ℝ) / δ_tar) + 2 * ℓ + 2) ≤ 3 * P + ν - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle3)
  have hℓm : 2 * ℓ ≤ m := by omega
  have hℓm1 : ℓ ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hn_ge_3P : 3 * P ≤ n := by
    have h1 := Nat.lt_div_mul_add (a := 3 * P + ν - 1) (b := ν) (by omega)
    have h2 : ((3 * P + ν - 1) / ν) * ν = n := by dsimp [n, m]; ring
    omega
  have hn_le_4P : n ≤ 4 * P := by
    have h1 : m * ν ≤ 3 * P + ν - 1 := Nat.div_mul_le_self (3 * P + ν - 1) ν
    have h2 : n = m * ν := by dsimp [n]; ring
    omega
  have h2ℓm_le : 2 * (ℓ : ℝ) / (m : ℝ) ≤ δ_tar / 10 := by
    have h1 : 20 * (ℓ : ℝ) / δ_tar ≤ (m : ℝ) := by
      have hc : Nat.ceil (20 * (ℓ : ℝ) / δ_tar) ≤ m := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : 20 * (ℓ : ℝ) ≤ (m : ℝ) * δ_tar := (div_le_iff₀ hδ_tar_pos).mp h1
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    linarith
  have hgood_pos_ss : 2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)) < 1 := by
    have : δ_tar ≤ 1 / 100 := min_le_left _ _
    linarith
  have hgood_pos_0 : 2 * (ℓ : ℝ) / (m : ℝ) + 8 / ((1 : ℝ) ^ 2 * (q : ℝ)) < 1 := by
    have h1 : 8 / ((1 : ℝ) ^ 2 * (q : ℝ)) ≤ 8 / (εb ^ 2 * (q : ℝ)) := by
      have hsq : εb ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hsq hq_pos.le)
    linarith
  -- Step 7: Seed `S0, E0` via `double_fibre_seed` and run 1 bootstrap step (`k = 0 → 1`)
  obtain ⟨S0, E0, hS0_lt, hE0_cov, hS0_card, _hE0_card, hDom0⟩ :=
    double_fibre_seed ν hν P (by omega) hPν ℓ hℓ1 hℓm1
  let ω0 : HeightProfile ν := (HeightProfile.flat ν 6 (by norm_num)).add (b.smul (1 / γ) (by positivity))
  have hCPlus0 : ∀ i : Fin ν, ∀ e : Fin 2, 1 + (1 : ℝ) ≤ CPlus (seedProfile ν) ω0 i e := by
    intro i e
    have hmono : (HeightProfile.flat ν 6 (by norm_num)).le ω0 := by
      refine ⟨fun a => ?_, ?_, ?_⟩
      · change (flat ν 6 _).bins a ≤ (flat ν 6 _).bins a + (1 / γ) * b.bins a
        linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) (b.hbins a)]
      · change 0 ≤ 0 + (1 / γ) * b.atomL
        linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) b.hatomL]
      · change 0 ≤ 0 + (1 / γ) * b.atomR
        linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) b.hatomR]
    have hfl := CPlus_flat_ge (by omega : 0 < ν) (seedProfile ν) 6 (by norm_num) i e
    have hmon := CPlus_mono_right (β := seedProfile ν) hmono i e
    change (1 / 3 : ℝ) * 6 ≤ _ at hfl
    linarith only [hfl, hmon]
  have hCMinus0 : ∀ i : Fin ν, ∀ e : Fin 2, 1 + (1 : ℝ) ≤ CMinus (seedProfile ν) ω0 i e := by
    intro i e
    have hmono : (HeightProfile.flat ν 6 (by norm_num)).le ω0 := by
      refine ⟨fun a => ?_, ?_, ?_⟩
      · change (flat ν 6 _).bins a ≤ (flat ν 6 _).bins a + (1 / γ) * b.bins a
        linarith only [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) (b.hbins a)]
      · change 0 ≤ 0 + (1 / γ) * b.atomL
        linarith only [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) b.hatomL]
      · change 0 ≤ 0 + (1 / γ) * b.atomR
        linarith only [mul_nonneg (show (0 : ℝ) ≤ 1 / γ by positivity) b.hatomR]
    have hfl := CMinus_flat_ge (by omega : 0 < ν) (seedProfile ν) 6 (by norm_num) i e
    have hmon := CMinus_mono_right (β := seedProfile ν) hmono i e
    change (1 / 3 : ℝ) * 6 ≤ _ at hfl
    linarith only [hfl, hmon]
  have hω0_mass : ω0.mass = 6 + b.mass / γ := by
    dsimp [ω0]
    rw [HeightProfile.mass_add, HeightProfile.mass_flat (by omega), HeightProfile.mass_smul]
    ring
  have hκ_bound0 : ω0.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ) / (ℓ : ℝ) + 1 ≤
      (Fintype.card (ZMod P) : ℝ) := by
    have hcardP : (Fintype.card (ZMod P) : ℝ) = (P : ℝ) := by rw [ZMod.card]
    have hU0_le : Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ)) ≤ 2 * (P : ℝ) := by
      have hle4 : ((ν * m : ℕ) : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast hn_le_4P
      calc Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ))
          ≤ Real.sqrt ((4 * (P : ℝ)) * (P : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle4 (Nat.cast_nonneg P))
        _ = Real.sqrt ((2 * (P : ℝ)) * (2 * (P : ℝ))) := by congr 1; ring
        _ = 2 * (P : ℝ) := Real.sqrt_mul_self (by positivity)
    rw [hcardP]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
    have h1 : ω0.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ)) * (q : ℝ) ≤ (P : ℝ) / 2 * (ℓ : ℝ) := by
      have ha : ω0.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ)) * (q : ℝ) ≤
          ω0.mass * (2 * (P : ℝ)) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU0_le ω0.mass_nonneg) (Nat.cast_nonneg q)
      have hb' : ω0.mass * (2 * (P : ℝ)) * (q : ℝ) ≤ (P : ℝ) / 2 * (4 * ((6 + b.mass / γ) + 1) * (q : ℝ)) := by
        rw [hω0_mass]; nlinarith [show (0 : ℝ) ≤ (P : ℝ) * (q : ℝ) by positivity]
      have hc : (P : ℝ) / 2 * (4 * ((6 + b.mass / γ) + 1) * (q : ℝ)) ≤ (P : ℝ) / 2 * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left hℓ_big_0 (by positivity)
      linarith
    have hdiv : ω0.mass * Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ)) * (q : ℝ) / (ℓ : ℝ) ≤ (P : ℝ) / 2 :=
      (div_le_iff₀ hℓ_pos).mpr h1
    linarith
  have hP_card_pos : 0 < Fintype.card (ZMod P) := by rw [ZMod.card]; omega
  obtain ⟨h1, S1, E1, hh1, hS1_lt, hE1_cov, hDom1, hσ1_raw, _hδ1_raw⟩ :=
    ruzsa_split_step hP_card_pos hν m ℓ hℓ1 hℓm S0 E0 hS0_lt hE0_cov (seedProfile ν) ω0 hDom0
      p0 (by omega) aR bR hsum q 1 zero_lt_one le_rfl hCPlus0 hCMinus0 hκ_bound0 hgood_pos_0
  have hbase : ∃ (G1 : Type) (_ : AddCommGroup G1) (_ : Fintype G1) (_ : DecidableEq G1)
      (S1 E1 : Finset (ℕ × G1)) (β1 : HeightProfile ν),
      IsFoldable G1 ∧
      P ≤ Fintype.card G1 ∧
      (∀ p ∈ S1, p.1 < ν * m) ∧
      (∀ d < ν * m, ∀ g : G1, (d, g) ∉ E1 → IsMeasured S1 d g) ∧
      b.le β1 ∧
      Dominates S1 β1 m ℓ (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ))) ∧
      ((S1.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card G1 : ℝ)) ≤ σ1_bound) := by
    refine ⟨ZMod P × RuzsaGroup p0 × (Fin (2 * h1) → ZMod q), inferInstance, inferInstance, inferInstance,
      S1, E1, ((seedProfile ν).smul α hα_nn).add (ω0.smul γ hγ_pos.le),
      isFoldable_step (isFoldable_zmod P (by omega)) p0 (by omega) h1 q hq_prime.two_le,
      ?_, hS1_lt, hE1_cov, ?_, hDom1, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
      have hH_pos : 1 ≤ Fintype.card (RuzsaGroup p0) := by
        dsimp [RuzsaGroup]; rw [Fintype.card_prod, ZMod.card, ZMod.card]; nlinarith
      have hW_pos : 1 ≤ Fintype.card (Fin (2 * h1) → ZMod q) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        exact Nat.one_le_pow _ _ (by omega)
      have hHW : 1 ≤ Fintype.card (RuzsaGroup p0) * Fintype.card (Fin (2 * h1) → ZMod q) :=
        Nat.mul_pos hH_pos hW_pos
      calc P = P * 1 := (mul_one _).symm
        _ ≤ P * (Fintype.card (RuzsaGroup p0) * Fintype.card (Fin (2 * h1) → ZMod q)) :=
            Nat.mul_le_mul_left _ hHW
    · -- `b.le ((seedProfile.smul α).add (ω0.smul γ))`
      have hγ_cancel : γ * (1 / γ) = 1 := mul_one_div_cancel hγ_pos.ne'
      refine ⟨fun a => ?_, ?_, ?_⟩
      · change b.bins a ≤ α * (seedProfile ν).bins a + γ * ((flat ν 6 (by norm_num)).bins a + (1 / γ) * b.bins a)
        have h1 : 0 ≤ α * (seedProfile ν).bins a := mul_nonneg hα_nn ((seedProfile ν).hbins a)
        have h2 : 0 ≤ γ * (flat ν 6 (by norm_num)).bins a := mul_nonneg hγ_pos.le ((flat ν 6 (by norm_num)).hbins a)
        have h3 : γ * ((1 / γ) * b.bins a) = b.bins a := by rw [← mul_assoc, hγ_cancel, one_mul]
        linarith only [h1, h2, h3]
      · change b.atomL ≤ α * (seedProfile ν).atomL + γ * (0 + (1 / γ) * b.atomL)
        have h1 : 0 ≤ α * (seedProfile ν).atomL := mul_nonneg hα_nn (seedProfile ν).hatomL
        have h3 : γ * ((1 / γ) * b.atomL) = b.atomL := by rw [← mul_assoc, hγ_cancel, one_mul]
        linarith
      · change b.atomR ≤ α * (seedProfile ν).atomR + γ * (0 + (1 / γ) * b.atomR)
        have h1 : 0 ≤ α * (seedProfile ν).atomR := mul_nonneg hα_nn (seedProfile ν).hatomR
        have h3 : γ * ((1 / γ) * b.atomR) = b.atomR := by rw [← mul_assoc, hγ_cancel, one_mul]
        linarith
    · -- `|S1| / U1 ≤ 11 + b.mass`
      have hS0_div : (S0.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) ≤ 3 := by
        have hU0_pos : 0 < Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) := by
          have : 0 < ν * m := Nat.mul_pos (by omega) hm_pos
          exact Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ hU0_pos]; exact hS0_card
      have hround0 : ((ν * m : ℕ) : ℝ) / (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ)) ≤ 2 := by
        have hU0_ge : ((ν * m : ℕ) : ℝ) / 2 ≤ Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) := by
          rw [ZMod.card]
          have hle4 : ((ν * m : ℕ) : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast hn_le_4P
          have hsq : (((ν * m : ℕ) : ℝ) / 2) ^ 2 ≤ ((ν * m : ℕ) : ℝ) * (P : ℝ) := by
            calc (((ν * m : ℕ) : ℝ) / 2) ^ 2
                = ((ν * m : ℕ) : ℝ) * (((ν * m : ℕ) : ℝ) / 4) := by ring
              _ ≤ ((ν * m : ℕ) : ℝ) * (P : ℝ) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hle4]) (Nat.cast_nonneg _)
          calc ((ν * m : ℕ) : ℝ) / 2
              = Real.sqrt ((((ν * m : ℕ) : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (((ν * m : ℕ) : ℝ) * (P : ℝ)) := Real.sqrt_le_sqrt hsq
        have hU0_pos : 0 < Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) := by
          have : 0 < ν * m := Nat.mul_pos (by omega) hm_pos
          exact Real.sqrt_pos.mpr (by positivity)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        rw [div_le_iff₀ (mul_pos hU0_pos hq_pos)]
        calc ((ν * m : ℕ) : ℝ) = 2 * (((ν * m : ℕ) : ℝ) / 2) * 1 := by ring
          _ ≤ 2 * Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hU0_ge (by norm_num)) hq1 zero_le_one (by positivity)
          _ = 2 * (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ)) := by ring
      have hγ_le1 : γ ≤ 1 := by linarith only [hα_add_γ_lt, hα_nn]
      have hγ_b : γ * (b.mass / γ) = b.mass := mul_div_cancel₀ b.mass hγ_pos.ne'
      have hα_s : α * ((S0.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ))) ≤ 3 := by
        calc α * ((S0.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)))
            ≤ 1 * 3 := mul_le_mul hα_lt1.le hS0_div (by positivity) zero_le_one
          _ = 3 := one_mul 3
      have hγ_s : γ * (ω0.mass + ((ν * m : ℕ) : ℝ) / (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ))) ≤
          8 + b.mass := by
        rw [hω0_mass]
        have hstep : γ * (6 + b.mass / γ + ((ν * m : ℕ) : ℝ) / (Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card (ZMod P) : ℝ)) * (q : ℝ))) ≤
            γ * (6 + b.mass / γ + 2) := mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le
        have hexp : γ * (6 + b.mass / γ + 2) = 8 * γ + γ * (b.mass / γ) := by ring
        rw [hexp, hγ_b] at hstep
        linarith
      dsimp [σ1_bound]
      linarith
  -- Step 8: Run `K` steady-state steps via `steady_state_tower`
  obtain ⟨GK, _, _, _, SK, EK, _βK, hFK, _hPK, hSK_lt, hEK_cov, _hleK, _hDomK, hσK, hδK⟩ :=
    steady_state_tower hν b hb m ℓ P hℓ1 hℓm (by omega) hn_le_4P
      p0 (by omega) aR bR hsum hbR1 q εb hεb_pos hεb_le1 h1_le hℓ_big_ss hgood_pos_ss
      σ1_bound hσ1_pos.le hbase K
  -- Bound `σK ≤ b.mass + 3 * η_σ / 4` and `δK ≤ δ_tar / 2`
  have hσK_le : (SK.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card GK : ℝ)) ≤
      b.mass + 3 * η_σ / 4 := by
    have hexp : (1 + εb) * b.mass = b.mass + εb * b.mass := by ring
    linarith only [hσK, hαK_σ, hεb_mass, hq_2, hexp]
  have hδK_le : (EK.card : ℝ) / (((ν * m : ℕ) : ℝ) * (Fintype.card GK : ℝ)) ≤ 6 * δ_tar / 10 := by
    have h1_sub_α_gt : γ < 1 - α := by linarith only [hα_add_γ_lt]
    have h1_sub_α2_gt : γ * (1 + α) < 1 - α ^ 2 := by
      have : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right h1_sub_α_gt (by linarith only [hα_nn])
    have h1_sub_α2_gt_γ : γ < 1 - α ^ 2 := by
      have h1 : γ ≤ γ * (1 + α) := by
        calc γ = γ * 1 := (mul_one γ).symm
          _ ≤ γ * (1 + α) := mul_le_mul_of_nonneg_left (by linarith only [hα_nn]) hγ_pos.le
      linarith only [h1, h1_sub_α2_gt]
    have h1_sub_α2_pos : 0 < 1 - α ^ 2 := by linarith only [hγ_pos, h1_sub_α2_gt_γ]
    -- Bound each of the 4 terms in `Estep / (1 - α²)`
    have ht1 : γ ^ 2 / (1 - α ^ 2) ≤ δ_tar / 10 := by
      calc γ ^ 2 / (1 - α ^ 2) ≤ γ ^ 2 / γ := div_le_div_of_nonneg_left (sq_nonneg γ) hγ_pos h1_sub_α2_gt_γ.le
        _ = γ := by rw [sq, mul_div_cancel_right₀ _ hγ_pos.ne']
        _ ≤ δ_tar / 10 := hγ_le_δ
    have ht2 : (2 / ((p0 - 1 : ℕ) : ℝ)) / (1 - α ^ 2) ≤ δ_tar / 10 := by
      calc (2 / ((p0 - 1 : ℕ) : ℝ)) / (1 - α ^ 2)
          ≤ (2 / ((p0 - 1 : ℕ) : ℝ)) / γ := div_le_div_of_nonneg_left (div_nonneg (by norm_num) (Nat.cast_nonneg _)) hγ_pos h1_sub_α2_gt_γ.le
        _ ≤ δ_tar / 10 := haxes_over
    have ht3 : (1 / ((ν * m : ℕ) : ℝ)) / (1 - α ^ 2) ≤ δ_tar / 10 := by
      have hn_pos_r : (0 : ℝ) < ((ν * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos)
      have hn_big : 10 / (γ * δ_tar) ≤ ((ν * m : ℕ) : ℝ) := by
        have hP_big : Nat.ceil (10 / (γ * δ_tar)) ≤ P := by
          have : P_min ≤ P := hP_ge
          dsimp [P_min] at this
          have h2 := le_trans (le_max_right _ _) this
          have h3 := le_trans (le_max_right _ _) h2
          omega
        have h1 : 10 / (γ * δ_tar) ≤ (P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hP_big)
        have h2 : (P : ℝ) ≤ ((ν * m : ℕ) : ℝ) := by exact_mod_cast (show P ≤ ν * m by omega)
        linarith only [h1, h2]
      have hmul : 10 ≤ ((ν * m : ℕ) : ℝ) * (γ * δ_tar) := (div_le_iff₀ (mul_pos hγ_pos hδ_tar_pos)).mp hn_big
      have hdivγ : (1 / ((ν * m : ℕ) : ℝ)) / γ ≤ δ_tar / 10 := by
        rw [div_div, div_le_iff₀ (mul_pos hn_pos_r hγ_pos)]
        have hre : δ_tar / 10 * (((ν * m : ℕ) : ℝ) * γ) = (((ν * m : ℕ) : ℝ) * (γ * δ_tar)) / 10 := by ring
        linarith only [hmul, hre]
      calc (1 / ((ν * m : ℕ) : ℝ)) / (1 - α ^ 2)
          ≤ (1 / ((ν * m : ℕ) : ℝ)) / γ := div_le_div_of_nonneg_left (div_nonneg zero_le_one hn_pos_r.le) hγ_pos h1_sub_α2_gt_γ.le
        _ ≤ δ_tar / 10 := hdivγ
    have ht4 : (2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))) / (1 - α ^ 2) ≤ 2 * δ_tar / 10 := by
      have hfac : 2 * α * γ / (1 - α ^ 2) ≤ 1 := by
        rw [div_le_one h1_sub_α2_pos]
        have h1 : 2 * α * γ ≤ 2 * α * (1 - α) := mul_le_mul_of_nonneg_left h1_sub_α_gt.le (mul_nonneg (by norm_num) hα_nn)
        have h2 : 2 * α * (1 - α) ≤ 1 - α ^ 2 := by
          have hsq : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
          have hid : (1 - α ^ 2) - 2 * α * (1 - α) = (1 - α) ^ 2 := by ring
          linarith only [hsq, hid]
        linarith only [h1, h2]
      have hrew : (2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))) / (1 - α ^ 2) =
          (2 * α * γ / (1 - α ^ 2)) * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ))) := by ring
      rw [hrew]
      have hnn_sum : 0 ≤ 2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)) :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg ℓ)) (Nat.cast_nonneg m))
          (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg εb) hq_pos.le))
      calc (2 * α * γ / (1 - α ^ 2)) * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))
          ≤ 1 * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ))) :=
            mul_le_mul_of_nonneg_right hfac hnn_sum
        _ ≤ 2 * δ_tar / 10 := by linarith only [h2ℓm_le, hq_εb]
    have hsplit : (γ ^ 2 + 2 / ((p0 - 1 : ℕ) : ℝ) + 1 / ((ν * m : ℕ) : ℝ) +
        2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))) / (1 - α ^ 2) =
        γ ^ 2 / (1 - α ^ 2) + (2 / ((p0 - 1 : ℕ) : ℝ)) / (1 - α ^ 2) +
        (1 / ((ν * m : ℕ) : ℝ)) / (1 - α ^ 2) +
        (2 * α * γ * (2 * (ℓ : ℝ) / (m : ℝ) + 8 / (εb ^ 2 * (q : ℝ)))) / (1 - α ^ 2) := by ring
    linarith only [hδK, hα2K_δ, ht1, ht2, ht3, ht4, hsplit]
  -- Step 9: Fold `GK` down to unlabeled `(S', E')` in `[n']` via `hFK`
  let ξ_fold : ℝ := min (δ_tar / 10) (η_σ / (4 * (b.mass + 2)))
  have hξ_pos : 0 < ξ_fold := lt_min (by linarith only [hδ_tar_pos]) (div_pos hη_σ_pos (by linarith only [b.mass_nonneg]))
  have hn_ge2 : 2 ≤ ν * m := by omega
  obtain ⟨n', S', E', hn'_ge, hS'_lt, hE'_cov, hσ', hδ'⟩ :=
    hFK (ν * m) hn_ge2 SK EK hSK_lt hEK_cov ξ_fold hξ_pos
  have h2n_le : 2 / ((ν * m : ℕ) : ℝ) ≤ δ_tar / 10 := by
    have hP_big : Nat.ceil (20 / δ_tar) ≤ P := by
      have : P_min ≤ P := hP_ge
      dsimp [P_min] at this
      have h2 := le_trans (le_max_right _ _) this
      have h3 := le_trans (le_max_right _ _) h2
      omega
    have h1 : 20 / δ_tar ≤ ((ν * m : ℕ) : ℝ) := by
      have ha : 20 / δ_tar ≤ (P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hP_big)
      have hb' : (P : ℝ) ≤ ((ν * m : ℕ) : ℝ) := by exact_mod_cast (show P ≤ ν * m by omega)
      linarith only [ha, hb']
    have hmul : 20 ≤ ((ν * m : ℕ) : ℝ) * δ_tar := (div_le_iff₀ hδ_tar_pos).mp h1
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos))]
    linarith only [hmul]
  have hσ'_le : (S'.card : ℝ) / Real.sqrt (n' : ℝ) ≤ b.mass + δR / 4 := by
    have hξ1 : ξ_fold ≤ η_σ / (4 * (b.mass + 2)) := min_le_right _ _
    have hξ_mul : ξ_fold * (b.mass + 3 * η_σ / 4) ≤ η_σ / 4 := by
      have hbm : b.mass + 3 * η_σ / 4 ≤ b.mass + 2 := by dsimp [η_σ]; linarith only [hδR_le1]
      have hmul : ξ_fold * (4 * (b.mass + 2)) ≤ η_σ := (le_div_iff₀ (by linarith only [b.mass_nonneg])).mp hξ1
      have h1 : ξ_fold * (b.mass + 3 * η_σ / 4) ≤ ξ_fold * (b.mass + 2) :=
        mul_le_mul_of_nonneg_left hbm hξ_pos.le
      linarith only [h1, hmul]
    have hstep1 : (1 + ξ_fold) * ((SK.card : ℝ) / Real.sqrt (((ν * m : ℕ) : ℝ) * (Fintype.card GK : ℝ))) ≤
        (1 + ξ_fold) * (b.mass + 3 * η_σ / 4) :=
      mul_le_mul_of_nonneg_left hσK_le (by linarith only [hξ_pos])
    have hexp : (1 + ξ_fold) * (b.mass + 3 * η_σ / 4) = b.mass + 3 * η_σ / 4 + ξ_fold * (b.mass + 3 * η_σ / 4) := by ring
    have hη_eq : η_σ = δR / 8 := rfl
    linarith only [hσ', hstep1, hexp, hξ_mul, hη_eq, hδR_pos]
  have hδ'_le : (E'.card : ℝ) / (n' : ℝ) ≤ 8 * δ_tar / 10 := by
    have hξ1 : ξ_fold ≤ δ_tar / 10 := min_le_left _ _
    linarith only [hδ', hδK_le, hξ1, h2n_le]
  -- Step 10: Patch exceptional distances with `Patching.patch_exceptional_distances`
  let L_big : ℕ := max L (Nat.ceil (4 * (b.mass + 1) ^ 2 / ε) + 2)
  let γ_patch : ℝ := min 1 (δR / (4 * (b.mass + 1)))
  have hγp_pos : 0 < γ_patch := lt_min one_pos (div_pos hδR_pos (by linarith only [b.mass_nonneg]))
  obtain ⟨N, A, hN_gt_Lbig, _hn'_le_N1, hRuler, hA_bound⟩ :=
    patch_exceptional_distances n' (by omega) S' E' hS'_lt hE'_cov L_big γ_patch hγp_pos
  have hN_gt_L : L < N := lt_of_le_of_lt (le_max_left _ _) hN_gt_Lbig
  refine ⟨N, hN_gt_L, A, hRuler, ?_⟩
  -- Final arithmetic: `A.card / √(N + 1) ≤ b.mass + δR` ⇒ `A.card² / N ≤ b.mass² + ε`
  have h1n'_le : 1 / (n' : ℝ) ≤ δ_tar / 10 := by
    have hn_le_n' : ((ν * m : ℕ) : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge
    have h1 : 1 / (n' : ℝ) ≤ 1 / ((ν * m : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm_pos)) hn_le_n'
    have h2 : 1 / ((ν * m : ℕ) : ℝ) ≤ 2 / ((ν * m : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ 1 / ((ν * m : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      have heq : 2 / ((ν * m : ℕ) : ℝ) = 1 / ((ν * m : ℕ) : ℝ) + 1 / ((ν * m : ℕ) : ℝ) := by ring
      linarith only [this, heq]
    linarith only [h1, h2, h2n_le]
  have h6sqrt : 6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ)) ≤ δR / 4 := by
    have hrad : 2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ) ≤ (δR / 24) ^ 2 := by
      have hδ_le_sq : δ_tar ≤ (δR / 48) ^ 2 := min_le_right _ _
      have hsq : 4 * (δR / 48) ^ 2 = (δR / 24) ^ 2 := by ring
      linarith only [hδ'_le, h1n'_le, hδ_le_sq, hsq, hδ_tar_pos]
    calc 6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ))
        ≤ 6 * Real.sqrt ((δR / 24) ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
      _ = 6 * (δR / 24) := by rw [Real.sqrt_sq (by linarith only [hδR_pos])]
      _ = δR / 4 := by ring
  have hγp_mul : γ_patch * (b.mass + δR / 4) ≤ δR / 2 := by
    have h1 : γ_patch ≤ δR / (4 * (b.mass + 1)) := min_le_right _ _
    have h2 : γ_patch * (4 * (b.mass + 1)) ≤ δR := (le_div_iff₀ (by linarith only [b.mass_nonneg])).mp h1
    have h2' : 4 * (γ_patch * (b.mass + 1)) ≤ δR := by
      have heq : γ_patch * (4 * (b.mass + 1)) = 4 * (γ_patch * (b.mass + 1)) := by ring
      linarith only [h2, heq]
    have h3 : γ_patch * (b.mass + δR / 4) ≤ γ_patch * (b.mass + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδR_le1]) hγp_pos.le
    linarith only [h2', h3, hδR_pos]
  have hA_le_R : (A.card : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ b.mass + δR := by
    have h1 : (1 + γ_patch) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) ≤ (1 + γ_patch) * (b.mass + δR / 4) :=
      mul_le_mul_of_nonneg_left hσ'_le (by linarith only [hγp_pos])
    have hexp : (1 + γ_patch) * (b.mass + δR / 4) = b.mass + δR / 4 + γ_patch * (b.mass + δR / 4) := by ring
    linarith only [hA_bound, h1, hexp, hγp_mul, h6sqrt]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hA_sq : (A.card : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * (b.mass + δR) ^ 2 := by
    have h1 : (A.card : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) * (b.mass + δR) := by
      have hdiv := (div_le_iff₀ (Real.sqrt_pos.mpr hN1_pos)).mp hA_le_R
      have hcomm : (b.mass + δR) * Real.sqrt ((N + 1 : ℕ) : ℝ) = Real.sqrt ((N + 1 : ℕ) : ℝ) * (b.mass + δR) := by ring
      linarith only [hdiv, hcomm]
    calc (A.card : ℝ) ^ 2 ≤ (Real.sqrt ((N + 1 : ℕ) : ℝ) * (b.mass + δR)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 * (b.mass + δR) ^ 2 := mul_pow _ _ 2
      _ = ((N + 1 : ℕ) : ℝ) * (b.mass + δR) ^ 2 := by rw [Real.sq_sqrt hN1_pos.le]
  have hR_sq : (b.mass + δR) ^ 2 ≤ b.mass ^ 2 + ε / 2 := by
    have h1 : δR * (8 * (b.mass + 1)) ≤ ε := (le_div_iff₀ (by linarith only [b.mass_nonneg])).mp hδR_le2
    have h2 : δR * (2 * b.mass + δR) ≤ δR * (2 * b.mass + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδR_le1]) hδR_pos.le
    have h3 : (b.mass + δR) ^ 2 = b.mass ^ 2 + δR * (2 * b.mass + δR) := by ring
    have h4 : δR * (2 * b.mass + 1) ≤ δR * (2 * (b.mass + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [b.mass_nonneg]) hδR_pos.le
    have h5 : δR * (8 * (b.mass + 1)) = 4 * (δR * (2 * (b.mass + 1))) := by ring
    linarith only [h1, h2, h3, h4, h5, hε]
  have hN_err : (b.mass + δR) ^ 2 / (N : ℝ) ≤ ε / 2 := by
    have hN_big : 4 * (b.mass + 1) ^ 2 / ε ≤ (N : ℝ) := by
      have hc : Nat.ceil (4 * (b.mass + 1) ^ 2 / ε) ≤ N := by
        have h1 := le_trans (le_max_right L _) hN_gt_Lbig.le
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : 4 * (b.mass + 1) ^ 2 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN_big
    have hsq_le : (b.mass + δR) ^ 2 ≤ (b.mass + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [b.mass_nonneg, hδR_pos]) (by linarith only [hδR_le1]) 2
    rw [div_le_iff₀ hN_pos]
    have hnn : (0 : ℝ) ≤ (b.mass + 1) ^ 2 := sq_nonneg _
    have hre : ε / 2 * (N : ℝ) = ((N : ℝ) * ε) / 2 := by ring
    linarith only [hmul, hsq_le, hnn, hre]
  have hdiv_step : (A.card : ℝ) ^ 2 / (N : ℝ) ≤ (b.mass + δR) ^ 2 + (b.mass + δR) ^ 2 / (N : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    have hN1_cast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hcancel : ((b.mass + δR) ^ 2 + (b.mass + δR) ^ 2 / (N : ℝ)) * (N : ℝ) =
        ((N : ℝ) + 1) * (b.mass + δR) ^ 2 := by
      field_simp [hN_pos.ne']
    rw [hcancel, ← hN1_cast]
    exact hA_sq
  linarith only [hdiv_step, hR_sq, hN_err]

end AutocorrRulers.Tower
