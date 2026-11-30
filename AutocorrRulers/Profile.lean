import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import AutocorrRulers.CarryFolding

/-!
# Height Profiles, Directional Pair Scores, and Double-Fibre Parabola Seed

Defines discrete height profiles `Profile ν` on `ν ≥ 2` bins with endpoint atoms at `0` (`atomL`)
and `n - 1` (`atomR`), deterministic domination `Dominates S β m ℓ U`, directional pair scores
`CPlus β ω i e` and `CMinus β ω i e`, exact self-symmetry `CPlus b b = CMinus b b`, and the
universal double-fibre parabola seed working for **every** `ν ≥ 2`.
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.CarryFolding

namespace AutocorrRulers.Profile

/-- A nonnegative discrete height profile on `ν` bins with left atom (`atomL`) and right atom (`atomR`). -/
structure HeightProfile (ν : ℕ) where
  bins : Fin ν → ℝ
  atomL : ℝ
  atomR : ℝ
  hbins : ∀ a, 0 ≤ bins a
  hatomL : 0 ≤ atomL
  hatomR : 0 ≤ atomR

namespace HeightProfile

variable {ν : ℕ}

/-- Safe bin lookup returning `0` outside `[0, ν)`. -/
def binAt (β : HeightProfile ν) (a : ℕ) : ℝ :=
  if h : a < ν then β.bins ⟨a, h⟩ else 0

lemma binAt_nonneg (β : HeightProfile ν) (a : ℕ) : 0 ≤ β.binAt a := by
  unfold binAt
  split_ifs with h
  · exact β.hbins ⟨a, h⟩
  · exact le_rfl

lemma binAt_of_lt (β : HeightProfile ν) {a : ℕ} (ha : a < ν) : β.binAt a = β.bins ⟨a, ha⟩ := by
  simp [binAt, ha]

/-- Total mass `|β| = ∑ a, β_a + β_L + β_R`. -/
def mass (β : HeightProfile ν) : ℝ :=
  (∑ a : Fin ν, β.bins a) + β.atomL + β.atomR

lemma mass_nonneg (β : HeightProfile ν) : 0 ≤ β.mass := by
  unfold mass
  have hsum : 0 ≤ ∑ a : Fin ν, β.bins a := Finset.sum_nonneg (fun a _ => β.hbins a)
  linarith [β.hatomL, β.hatomR]

/-- Coordinatewise addition of profiles. -/
def add (β ω : HeightProfile ν) : HeightProfile ν where
  bins a := β.bins a + ω.bins a
  atomL := β.atomL + ω.atomL
  atomR := β.atomR + ω.atomR
  hbins a := add_nonneg (β.hbins a) (ω.hbins a)
  hatomL := add_nonneg β.hatomL ω.hatomL
  hatomR := add_nonneg β.hatomR ω.hatomR

/-- Nonnegative scalar multiplication of a profile. -/
def smul (c : ℝ) (hc : 0 ≤ c) (β : HeightProfile ν) : HeightProfile ν where
  bins a := c * β.bins a
  atomL := c * β.atomL
  atomR := c * β.atomR
  hbins a := mul_nonneg hc (β.hbins a)
  hatomL := mul_nonneg hc β.hatomL
  hatomR := mul_nonneg hc β.hatomR

/-- Flat profile with constant bin mass `c / ν` and zero atoms. -/
def flat (ν : ℕ) (c : ℝ) (hc : 0 ≤ c) : HeightProfile ν where
  bins _ := c / (ν : ℝ)
  atomL := 0
  atomR := 0
  hbins _ := div_nonneg hc (Nat.cast_nonneg ν)
  hatomL := le_rfl
  hatomR := le_rfl

/-- Coordinatewise order `β ≤ β'`. -/
def le (β β' : HeightProfile ν) : Prop :=
  (∀ a, β.bins a ≤ β'.bins a) ∧ β.atomL ≤ β'.atomL ∧ β.atomR ≤ β'.atomR

lemma mass_add (β ω : HeightProfile ν) : (β.add ω).mass = β.mass + ω.mass := by
  simp only [mass, add, Finset.sum_add_distrib]
  ring

lemma mass_smul (c : ℝ) (hc : 0 ≤ c) (β : HeightProfile ν) :
    (β.smul c hc).mass = c * β.mass := by
  simp only [mass, smul, ← Finset.mul_sum]
  ring

lemma mass_flat (hν : 0 < ν) (c : ℝ) (hc : 0 ≤ c) :
    (flat ν c hc).mass = c := by
  simp only [mass, flat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  have hνr : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hνr]

lemma binAt_add (β ω : HeightProfile ν) (a : ℕ) :
    (β.add ω).binAt a = β.binAt a + ω.binAt a := by
  unfold binAt
  split_ifs <;> simp [add]

lemma binAt_smul (c : ℝ) (hc : 0 ≤ c) (β : HeightProfile ν) (a : ℕ) :
    (β.smul c hc).binAt a = c * β.binAt a := by
  unfold binAt
  split_ifs <;> simp [smul]

lemma le_binAt {β β' : HeightProfile ν} (h : β.le β') (a : ℕ) : β.binAt a ≤ β'.binAt a := by
  unfold binAt
  split_ifs with ha
  · exact h.1 ⟨a, ha⟩
  · exact le_rfl

/-- Forward directional pair score `C_+(β, ω)(i, e)` counting `(mark of β, mark of ω)` with
`y - s` in bin `i` (endpoint `e ∈ {0, 1}`):
`C_+(β, ω)(i, e) = ν * (∑_{a < ν} β_a ω_{a + i + e} + β_L ω_i + ω_R β_{ν - 1 - i})`. -/
def CPlus (β ω : HeightProfile ν) (i : Fin ν) (e : Fin 2) : ℝ :=
  (ν : ℝ) * ((∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + e.1)) +
    β.atomL * ω.bins i + ω.atomR * β.bins ⟨ν - 1 - i.1, by omega⟩)

/-- Backward directional pair score `C_-(β, ω)(i, e)` counting `(mark of ω, mark of β)` with
`s - y` in bin `i` (endpoint `e ∈ {0, 1}`), equal to `C_+(ω, β)(i, e)`. -/
def CMinus (β ω : HeightProfile ν) (i : Fin ν) (e : Fin 2) : ℝ :=
  CPlus ω β i e

lemma CPlus_self_eq_CMinus (b : HeightProfile ν) (i : Fin ν) (e : Fin 2) :
    CPlus b b i e = CMinus b b i e := rfl

lemma CPlus_mono_left {β β' ω : HeightProfile ν} (h : β.le β') (i : Fin ν) (e : Fin 2) :
    CPlus β ω i e ≤ CPlus β' ω i e := by
  unfold CPlus
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ν)
  have h1 : ∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + e.1) ≤
      ∑ a : Fin ν, β'.bins a * ω.binAt (a.1 + i.1 + e.1) := by
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_right (h.1 a) (ω.binAt_nonneg _)
  have h2 : β.atomL * ω.bins i ≤ β'.atomL * ω.bins i :=
    mul_le_mul_of_nonneg_right h.2.1 (ω.hbins i)
  have h3 : ω.atomR * β.bins ⟨ν - 1 - i.1, by omega⟩ ≤ ω.atomR * β'.bins ⟨ν - 1 - i.1, by omega⟩ :=
    mul_le_mul_of_nonneg_left (h.1 _) ω.hatomR
  linarith

lemma CPlus_mono_right {β ω ω' : HeightProfile ν} (h : ω.le ω') (i : Fin ν) (e : Fin 2) :
    CPlus β ω i e ≤ CPlus β ω' i e := by
  unfold CPlus
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ν)
  have h1 : ∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + e.1) ≤
      ∑ a : Fin ν, β.bins a * ω'.binAt (a.1 + i.1 + e.1) := by
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (le_binAt h _) (β.hbins a)
  have h2 : β.atomL * ω.bins i ≤ β.atomL * ω'.bins i :=
    mul_le_mul_of_nonneg_left (h.1 i) β.hatomL
  have h3 : ω.atomR * β.bins ⟨ν - 1 - i.1, by omega⟩ ≤ ω'.atomR * β.bins ⟨ν - 1 - i.1, by omega⟩ :=
    mul_le_mul_of_nonneg_right h.2.2 (β.hbins _)
  linarith

lemma CMinus_mono_left {β β' ω : HeightProfile ν} (h : β.le β') (i : Fin ν) (e : Fin 2) :
    CMinus β ω i e ≤ CMinus β' ω i e :=
  CPlus_mono_right h i e

lemma CMinus_mono_right {β ω ω' : HeightProfile ν} (h : ω.le ω') (i : Fin ν) (e : Fin 2) :
    CMinus β ω i e ≤ CMinus β ω' i e :=
  CPlus_mono_left h i e

lemma CPlus_smul_left (c : ℝ) (hc : 0 ≤ c) (β ω : HeightProfile ν) (i : Fin ν) (e : Fin 2) :
    CPlus (β.smul c hc) ω i e = c * CPlus β ω i e := by
  unfold CPlus smul
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma CPlus_smul_right (c : ℝ) (hc : 0 ≤ c) (β ω : HeightProfile ν) (i : Fin ν) (e : Fin 2) :
    CPlus β (ω.smul c hc) i e = c * CPlus β ω i e := by
  unfold CPlus
  have h1 : ∑ a : Fin ν, β.bins a * (ω.smul c hc).binAt (a.1 + i.1 + e.1) =
      c * ∑ a : Fin ν, β.bins a * ω.binAt (a.1 + i.1 + e.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [binAt_smul]; ring
  rw [h1]
  simp only [smul]
  ring

lemma CPlus_flat_ge (hν : 0 < ν) (β : HeightProfile ν) (c : ℝ) (hc : 0 ≤ c)
    (i : Fin ν) (e : Fin 2) :
    β.atomL * c ≤ CPlus β (flat ν c hc) i e := by
  unfold CPlus
  have hsum : 0 ≤ ∑ a : Fin ν, β.bins a * (flat ν c hc).binAt (a.1 + i.1 + e.1) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (β.hbins a) (binAt_nonneg _ _))
  have hνr : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : (ν : ℝ) * (β.atomL * (c / (ν : ℝ))) = β.atomL * c := by
    field_simp [hνr]
  have hge : (ν : ℝ) * (β.atomL * (c / (ν : ℝ))) ≤
      (ν : ℝ) * ((∑ a : Fin ν, β.bins a * (flat ν c hc).binAt (a.1 + i.1 + e.1)) +
        β.atomL * (flat ν c hc).bins i + (flat ν c hc).atomR * β.bins ⟨ν - 1 - i.1, by omega⟩) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ν)
    change β.atomL * (c / (ν : ℝ)) ≤ _ + β.atomL * (c / (ν : ℝ)) + 0 * _
    linarith
  linarith

lemma CMinus_flat_ge (hν : 0 < ν) (β : HeightProfile ν) (c : ℝ) (hc : 0 ≤ c)
    (i : Fin ν) (e : Fin 2) :
    β.atomR * c ≤ CMinus β (flat ν c hc) i e := by
  unfold CMinus CPlus
  have hsum : 0 ≤ ∑ a : Fin ν, (flat ν c hc).bins a * β.binAt (a.1 + i.1 + e.1) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg ((flat ν c hc).hbins a) (β.binAt_nonneg _))
  have hνr : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : (ν : ℝ) * (β.atomR * (c / (ν : ℝ))) = β.atomR * c := by
    field_simp [hνr]
  have hge : (ν : ℝ) * (β.atomR * (c / (ν : ℝ))) ≤
      (ν : ℝ) * ((∑ a : Fin ν, (flat ν c hc).bins a * β.binAt (a.1 + i.1 + e.1)) +
        (flat ν c hc).atomL * β.bins i + β.atomR * (flat ν c hc).bins ⟨ν - 1 - i.1, by omega⟩) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ν)
    change β.atomR * (c / (ν : ℝ)) ≤ _ + 0 * _ + β.atomR * (c / (ν : ℝ))
    linarith
  linarith

lemma bins_le_mass (β : HeightProfile ν) (a : Fin ν) : β.bins a ≤ β.mass := by
  unfold mass
  have h1 : β.bins a ≤ ∑ b : Fin ν, β.bins b :=
    Finset.single_le_sum (fun b _ => β.hbins b) (Finset.mem_univ a)
  linarith [β.hatomL, β.hatomR]

lemma atomL_le_mass (β : HeightProfile ν) : β.atomL ≤ β.mass := by
  unfold mass
  have hsum : 0 ≤ ∑ b : Fin ν, β.bins b := Finset.sum_nonneg (fun b _ => β.hbins b)
  linarith [β.hatomR]

lemma atomR_le_mass (β : HeightProfile ν) : β.atomR ≤ β.mass := by
  unfold mass
  have hsum : 0 ≤ ∑ b : Fin ν, β.bins b := Finset.sum_nonneg (fun b _ => β.hbins b)
  linarith [β.hatomL]

end HeightProfile

/-- Height fibre `S_j = {g ∈ G : (j, g) ∈ S}`. -/
def heightFibre {G : Type*} [DecidableEq G] (S : Finset (ℕ × G)) (j : ℕ) : Finset G :=
  (S.filter (fun p => p.1 = j)).image Prod.snd

lemma card_heightFibre {G : Type*} [DecidableEq G] (S : Finset (ℕ × G)) (j : ℕ) :
    (heightFibre S j).card = (S.filter (fun p => p.1 = j)).card := by
  unfold heightFibre
  apply Finset.card_image_of_injOn
  intro p1 hp1 p2 hp2 heq
  simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
  exact Prod.ext (hp1.2.trans hp2.2.symm) heq

lemma mem_heightFibre {G : Type*} [DecidableEq G] {S : Finset (ℕ × G)} {j : ℕ} {g : G} :
    g ∈ heightFibre S j ↔ (j, g) ∈ S := by
  unfold heightFibre
  constructor
  · intro hg
    obtain ⟨⟨j', g'⟩, hmem, hEq⟩ := Finset.mem_image.mp hg
    simp only [Finset.mem_filter] at hmem
    simp only at hEq
    subst hEq; rw [← hmem.2]; exact hmem.1
  · intro hmem
    exact Finset.mem_image.mpr ⟨(j, g), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

lemma sum_card_heightFibre {G : Type*} [DecidableEq G] (S : Finset (ℕ × G)) (n : ℕ)
    (hS : ∀ p ∈ S, p.1 < n) :
    ∑ j ∈ Finset.range n, (heightFibre S j).card = S.card := by
  have h1 : ∀ j ∈ Finset.range n, (heightFibre S j).card = (S.filter (fun p => p.1 = j)).card :=
    fun j _ => card_heightFibre S j
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp; exact ⟨p.1, hS p hp, hp, rfl⟩
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hij (hp1.2.symm.trans hp2.2)

/-- Deterministic profile domination (with both left atom at `[0, ℓ)` and right atom at `[n - ℓ, n)`). -/
def Dominates {G : Type*} [DecidableEq G] {ν : ℕ}
    (S : Finset (ℕ × G)) (β : HeightProfile ν) (m ℓ : ℕ) (U : ℝ) : Prop :=
  (∀ a : Fin ν, ∀ j : ℕ, a.1 * m ≤ j → j < (a.1 + 1) * m →
    β.bins a * U / (m : ℝ) ≤ ((heightFibre S j).card : ℝ)) ∧
  (β.atomL * U ≤ ∑ j ∈ Finset.range ℓ,
    (((heightFibre S j).card : ℝ) - β.binAt 0 * U / (m : ℝ))) ∧
  (β.atomR * U ≤ ∑ j ∈ Finset.Ico (ν * m - ℓ) (ν * m),
    (((heightFibre S j).card : ℝ) - β.binAt (ν - 1) * U / (m : ℝ)))

/-- Seed profile `b₀` with zero bin masses and equal endpoint atoms `1/3` at both `0` and `n - 1`. -/
def seedProfile (ν : ℕ) : HeightProfile ν where
  bins _ := 0
  atomL := 1 / 3
  atomR := 1 / 3
  hbins _ := le_rfl
  hatomL := by norm_num
  hatomR := by norm_num

/-- Universal double-fibre parabola seed in `[n] × ZMod P`, valid for EVERY `ν ≥ 2` and odd prime `P ≥ 5`
with `m = (3 * P + ν - 1) / ν` and `n = ν * m`. Covers every `(d, g)` with `1 ≤ d < n` and `¬ (P ∣ d)`,
satisfies `|S₀| ≤ 3 * √(n * P)`, and dominates `seedProfile ν` for every `1 ≤ ℓ ≤ m`. -/
theorem double_fibre_seed (ν : ℕ) (hν : 2 ≤ ν) (P : ℕ) [Fact P.Prime] (hP5 : 5 ≤ P)
    (hPν : 2 * ν ≤ P) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (_hℓm : ℓ ≤ (3 * P + ν - 1) / ν) :
    let m := (3 * P + ν - 1) / ν
    let n := ν * m
    let U := Real.sqrt ((n : ℝ) * (Fintype.card (ZMod P) : ℝ))
    ∃ (S0 E0 : Finset (ℕ × ZMod P)),
      (∀ p ∈ S0, p.1 < n) ∧
      (∀ d < n, ∀ g : ZMod P, (d, g) ∉ E0 → IsMeasured S0 d g) ∧
      (S0.card : ℝ) ≤ 3 * U ∧
      (E0.card : ℝ) ≤ 2 * (n : ℝ) ∧
      Dominates S0 (seedProfile ν) m ℓ U := by
  classical
  intro m n U
  haveI : NeZero P := ⟨by omega⟩
  have hν_pos : 0 < ν := by omega
  have hm_ge1 : 1 ≤ m := by
    show 1 ≤ (3 * P + ν - 1) / ν
    have : ν ≤ 3 * P + ν - 1 := by omega
    exact Nat.le_div_iff_mul_le hν_pos |>.mpr (by omega)
  have hn_ge3P : 3 * P ≤ n := by
    show 3 * P ≤ ν * ((3 * P + ν - 1) / ν)
    have hdiv := Nat.div_add_mod (3 * P + ν - 1) ν
    have hmod := Nat.mod_lt (3 * P + ν - 1) hν_pos
    omega
  have hn_lt4P : n < 4 * P := by
    show ν * ((3 * P + ν - 1) / ν) < 4 * P
    have hle : ν * ((3 * P + ν - 1) / ν) ≤ 3 * P + ν - 1 := Nat.mul_div_le _ _
    omega
  have hn_pos : 0 < n := by omega
  -- Define S0 = ({0} × ZMod P) ∪ ({n - 1} × ZMod P) ∪ {(j, j^2) : P ≤ j < n}
  let F0 : Finset (ℕ × ZMod P) := (Finset.univ : Finset (ZMod P)).image (fun g => (0, g))
  let F1 : Finset (ℕ × ZMod P) := (Finset.univ : Finset (ZMod P)).image (fun g => (n - 1, g))
  let Arc : Finset (ℕ × ZMod P) := (Finset.Ico P n).image (fun j => (j, ((j : ZMod P) ^ 2)))
  let S0 : Finset (ℕ × ZMod P) := F0 ∪ F1 ∪ Arc
  -- Exceptional set E0 = {(d, g) : d < n ∧ (d = 0 ∨ P ∣ d)}
  let E0 : Finset (ℕ × ZMod P) :=
    ((Finset.range n).filter (fun d => d = 0 ∨ P ∣ d)) ×ˢ (Finset.univ : Finset (ZMod P))
  refine ⟨S0, E0, ?_, ?_, ?_, ?_, ?_⟩
  · -- Heights < n
    intro p hp
    simp only [S0, F0, F1, Arc, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
               true_and, Finset.mem_Ico] at hp
    rcases hp with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨j, ⟨_, hj⟩, rfl⟩
    · exact hn_pos
    · omega
    · exact hj
  · -- Coverage outside E0
    intro d hd g hnotE
    have hd_ne0 : d ≠ 0 ∧ ¬ (P ∣ d) := by
      by_contra h
      apply hnotE
      simp only [E0, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true]
      refine ⟨hd, ?_⟩
      tauto
    obtain ⟨hd0, hPndvd⟩ := hd_ne0
    by_cases hdP : P ≤ d
    · -- Use (d, d^2) ∈ Arc and (0, d^2 - g) ∈ F0
      refine ⟨(d, (d : ZMod P) ^ 2), ?_, (0, (d : ZMod P) ^ 2 - g), ?_, by omega, by ring⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_Ico.mpr ⟨hdP, hd⟩, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    · -- 1 ≤ d < P: solve 2 * d * j ≡ g - d^2 mod P with P ≤ j < 2 * P
      have h2d_ne0 : (2 * (d : ZMod P)) ≠ 0 := by
        have h2ne : (2 : ZMod P) ≠ 0 := by
          intro h20
          have hdvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp h20
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hdne : (d : ZMod P) ≠ 0 := by
          intro hd_z
          exact hPndvd ((ZMod.natCast_eq_zero_iff d P).mp hd_z)
        exact mul_ne_zero h2ne hdne
      let jz : ZMod P := (g - (d : ZMod P) ^ 2) / (2 * (d : ZMod P))
      let j : ℕ := P + jz.val
      have hj_lo : P ≤ j := Nat.le_add_right P _
      have hj_lt2P : j < 2 * P := by have := ZMod.val_lt jz; omega
      have hjd_lt : j + d < n := by omega
      have hcast_j : (j : ZMod P) = jz := by
        simp only [j, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
      refine ⟨(j + d, ((j + d : ℕ) : ZMod P) ^ 2), ?_, (j, (j : ZMod P) ^ 2), ?_, rfl, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + d, Finset.mem_Ico.mpr ⟨by omega, hjd_lt⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_lo, by omega⟩, rfl⟩)
      · change ((j + d : ℕ) : ZMod P) ^ 2 - (j : ZMod P) ^ 2 = g
        push_cast
        rw [hcast_j]
        have hmul : 2 * (d : ZMod P) * jz = g - (d : ZMod P) ^ 2 := mul_div_cancel₀ _ h2d_ne0
        linear_combination hmul
  · -- Cardinality bound |S0| ≤ 3 * U
    have hS0_le : S0.card ≤ 2 * P + (n - P) := by
      calc S0.card ≤ (F0 ∪ F1).card + Arc.card := Finset.card_union_le _ _
        _ ≤ F0.card + F1.card + Arc.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ P + P + (n - P) := by
            have h1 : F0.card ≤ P := Finset.card_image_le.trans (by simp [ZMod.card])
            have h2 : F1.card ≤ P := Finset.card_image_le.trans (by simp [ZMod.card])
            have h3 : Arc.card ≤ n - P := Finset.card_image_le.trans (by rw [Nat.card_Ico])
            omega
        _ = 2 * P + (n - P) := by omega
    have hS0_le5P : (S0.card : ℝ) ≤ 5 * (P : ℝ) := by
      have : S0.card ≤ 5 * P := by omega
      exact_mod_cast this
    have hU_sq : U ^ 2 = (n : ℝ) * (P : ℝ) := by
      show (Real.sqrt ((n : ℝ) * (Fintype.card (ZMod P) : ℝ))) ^ 2 = (n : ℝ) * (P : ℝ)
      rw [Real.sq_sqrt (by positivity), ZMod.card]
    have h3U_sq : 25 * (P : ℝ) ^ 2 ≤ (3 * U) ^ 2 := by
      have h3P : 3 * (P : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3P
      have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      nlinarith [hU_sq]
    have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
    nlinarith [hS0_le5P, h3U_sq, sq_nonneg ((S0.card : ℝ) - 3 * U)]
  · -- Exceptional set |E0| ≤ 2 * n
    have hfilt : ((Finset.range n).filter (fun d => d = 0 ∨ P ∣ d)).card ≤ 4 := by
      have hsub : (Finset.range n).filter (fun d => d = 0 ∨ P ∣ d) ⊆ {0, P, 2 * P, 3 * P} := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hd.2 with rfl | ⟨k, rfl⟩
        · left; rfl
        · have hk : k < 4 := by nlinarith
          interval_cases k
          · left; ring
          · right; left; ring
          · right; right; left; ring
          · right; right; right; ring
      have hcard4 : ({0, P, 2 * P, 3 * P} : Finset ℕ).card ≤ 4 := by
        calc ({0, P, 2 * P, 3 * P} : Finset ℕ).card
            ≤ ({P, 2 * P, 3 * P} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({2 * P, 3 * P} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
          _ ≤ ({3 * P} : Finset ℕ).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
          _ = 4 := by simp
      exact (Finset.card_le_card hsub).trans hcard4
    have hE_le : E0.card ≤ 4 * P := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right P hfilt
    have h4P_le : (4 * P : ℕ) ≤ 2 * n := by omega
    exact_mod_cast hE_le.trans h4P_le
  · -- Dominates S0 (seedProfile ν) m ℓ U
    refine ⟨?_, ?_, ?_⟩
    · intro a j _ _
      simp [seedProfile]
    · -- Left atom at j = 0 ∈ range ℓ
      have hbin0 : (seedProfile ν).binAt 0 = 0 := by unfold HeightProfile.binAt seedProfile; split_ifs; rfl
      rw [hbin0]
      simp only [zero_mul, zero_div, sub_zero]
      change (1 / 3 : ℝ) * U ≤ _
      have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
      have h0_card : (heightFibre S0 0).card = P := by
        have hEq : heightFibre S0 0 = (Finset.univ : Finset (ZMod P)) := by
          ext g
          simp only [mem_heightFibre, Finset.mem_univ, iff_true]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩))
        rw [hEq, Finset.card_univ, ZMod.card]
      have hle_sum : ((heightFibre S0 0).card : ℝ) ≤
          ∑ j ∈ Finset.range ℓ, ((heightFibre S0 j).card : ℝ) :=
        Finset.single_le_sum (f := fun j => ((heightFibre S0 j).card : ℝ))
          (fun j _ => Nat.cast_nonneg _) h0_mem
      rw [h0_card] at hle_sum
      have hU_le : U ≤ 2 * (P : ℝ) := by
        have hU_sq : U ^ 2 = (n : ℝ) * (P : ℝ) := by
          show (Real.sqrt ((n : ℝ) * (Fintype.card (ZMod P) : ℝ))) ^ 2 = (n : ℝ) * (P : ℝ)
          rw [Real.sq_sqrt (by positivity), ZMod.card]
        have hn4 : (n : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast hn_lt4P.le
        have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
        have hU0 : 0 ≤ U := Real.sqrt_nonneg _
        nlinarith [hU_sq]
      linarith
    · -- Right atom at j = n - 1 ∈ Ico (n - ℓ) n
      have hbinL : (seedProfile ν).binAt (ν - 1) = 0 := by unfold HeightProfile.binAt seedProfile; split_ifs <;> rfl
      rw [hbinL]
      simp only [zero_mul, zero_div, sub_zero]
      change (1 / 3 : ℝ) * U ≤ _
      have hlast_mem : n - 1 ∈ Finset.Ico (n - ℓ) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlast_card : (heightFibre S0 (n - 1)).card = P := by
        have hEq : heightFibre S0 (n - 1) = (Finset.univ : Finset (ZMod P)) := by
          ext g
          simp only [mem_heightFibre, Finset.mem_univ, iff_true]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩))
        rw [hEq, Finset.card_univ, ZMod.card]
      have hle_sum : ((heightFibre S0 (n - 1)).card : ℝ) ≤
          ∑ j ∈ Finset.Ico (n - ℓ) n, ((heightFibre S0 j).card : ℝ) :=
        Finset.single_le_sum (f := fun j => ((heightFibre S0 j).card : ℝ))
          (fun j _ => Nat.cast_nonneg _) hlast_mem
      rw [hlast_card] at hle_sum
      have hU_le : U ≤ 2 * (P : ℝ) := by
        have hU_sq : U ^ 2 = (n : ℝ) * (P : ℝ) := by
          show (Real.sqrt ((n : ℝ) * (Fintype.card (ZMod P) : ℝ))) ^ 2 = (n : ℝ) * (P : ℝ)
          rw [Real.sq_sqrt (by positivity), ZMod.card]
        have hn4 : (n : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast hn_lt4P.le
        have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
        have hU0 : 0 ≤ U := Real.sqrt_nonneg _
        nlinarith [hU_sq]
      linarith

end AutocorrRulers.Profile

