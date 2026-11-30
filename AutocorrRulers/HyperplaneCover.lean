import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lemma 2: Simultaneous Covers by Hyperplanes over F_q

Given a prime `q`, finite sets `B`, `Y`, and a finite nonempty index set `D` with
edge-disjoint matchings `M d ⊆ B × Y` of size `q + 1`, we construct a finite-dimensional
`ZMod q`-vector space `V` of dimension `2 * h` together with subspaces `P b` (dim `h`)
and `R y` (dim `h - 1`) such that:
1. `P b ⊔ P b' = ⊤` for all `b ≠ b'`, and
2. `∀ d : D, ∀ v : V, ∃ p ∈ M d, v ∈ P p.1 ⊔ R p.2`.
-/

noncomputable section

open scoped BigOperators
open Module

namespace AutocorrRulers.HyperplaneCover

section Helpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Every nonzero element `w : E` admits an `F`-linear functional `f : E →ₗ[F] F` with `f w = 1`. -/
lemma exists_functional_eq_one [FiniteDimensional F E] {w : E} (hw : w ≠ 0) :
    ∃ f : E →ₗ[F] F, f w = 1 := by
  have hspan : (Submodule.span F ({w} : Set E)).subtype (⟨w, Submodule.subset_span rfl⟩) = w := rfl
  let g : Submodule.span F ({w} : Set E) →ₗ[F] F :=
    (LinearEquiv.toSpanNonzeroSingleton F E w hw).symm.toLinearMap
  have hg : g ⟨w, Submodule.subset_span rfl⟩ = 1 := by
    apply (LinearEquiv.toSpanNonzeroSingleton F E w hw).injective
    simp [g]
  obtain ⟨f, hf⟩ := LinearMap.exists_extend g
  refine ⟨f, ?_⟩
  have := LinearMap.congr_fun hf ⟨w, Submodule.subset_span rfl⟩
  simpa [hg] using this

end Helpers

private abbrev HCU (B E : Type) := E × (B → E)
private abbrev HCX (D B E : Type) := D → HCU B E
private abbrev HCW (D B E : Type) := HCX D B E × HCX D B E

/-- Main Simultaneous Hyperplane Cover Lemma (Lemma 2). -/
theorem simultaneous_hyperplane_cover
    (q : ℕ) [Fact q.Prime]
    {B Y D : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Nonempty D]
    (M : D → Finset (B × Y))
    (hcard : ∀ d, (M d).card = q + 1)
    (hleft : ∀ d b b' y, (b, y) ∈ M d → (b', y) ∈ M d → b = b')
    (hright : ∀ d b y y', (b, y) ∈ M d → (b, y') ∈ M d → y = y')
    (hdisj : ∀ d d' p, p ∈ M d → p ∈ M d' → d = d') :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : FiniteDimensional (ZMod q) V)
      (h : ℕ) (P : B → Submodule (ZMod q) V) (R : Y → Submodule (ZMod q) V),
      1 ≤ h ∧
      finrank (ZMod q) V = 2 * h ∧
      (∀ b, finrank (ZMod q) (P b) = h) ∧
      (∀ y, finrank (ZMod q) (R y) = h - 1) ∧
      (∀ b b', b ≠ b' → P b ⊔ P b' = ⊤) ∧
      (∀ d, ∀ v : V, ∃ p ∈ M d, v ∈ P p.1 ⊔ R p.2) := by
  classical
  let F := ZMod q
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hq_ge2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  -- Choose extension degree r ≥ 2 large enough so |E| > |B| + q + 2
  let r : ℕ := max 2 (Fintype.card B + q + 3)
  have hr_pos : 0 < r := by omega
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  let E := GaloisField q r
  letI : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = q ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q r hr_pos.ne'
  have hqr_gt : Fintype.card B + q + 2 < q ^ r := by
    have hpow : r < q ^ r := Nat.lt_pow_self (by omega : 1 < q)
    omega
  -- Pick θ ∈ E \ range(algebraMap F E)
  have hθ_ex : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective (algebraMap F E) := fun x => h x
    have hle : Fintype.card E ≤ Fintype.card F := Fintype.card_le_of_surjective _ hsurj
    rw [hE_card, ZMod.card] at hle
    have hlt : q < q ^ r := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨θ, hθ⟩ := hθ_ex
  -- The q + 1 plane-line representatives in E × E
  let linePair : Option F → E × E
    | none => (1, 0)
    | some t => (θ + algebraMap F E t, 1)
  have hline_fst_ne : ∀ o : Option F, (linePair o).1 ≠ 0 := by
    intro o
    cases o with
    | none => simp [linePair]
    | some t =>
      simp only [linePair]
      intro h0
      apply hθ
      refine ⟨-t, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left h0).symm
  let lineSlope (o : Option F) : E := (linePair o).2 / (linePair o).1
  have hlineSlope_inj : Function.Injective lineSlope := by
    intro o1 o2 hEq
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some t2 =>
        simp only [lineSlope, linePair, zero_div] at hEq
        have h1 : (1 : E) / (θ + algebraMap F E t2) ≠ 0 :=
          div_ne_zero one_ne_zero (hline_fst_ne (some t2))
        exact absurd hEq.symm h1
    | some t1 =>
      cases o2 with
      | none =>
        simp only [lineSlope, linePair, zero_div] at hEq
        have h1 : (1 : E) / (θ + algebraMap F E t1) ≠ 0 :=
          div_ne_zero one_ne_zero (hline_fst_ne (some t1))
        exact absurd hEq h1
      | some t2 =>
        simp only [lineSlope, linePair, one_div] at hEq
        have hinv := inv_injective hEq
        have hadd : algebraMap F E t1 = algebraMap F E t2 := add_left_cancel hinv
        exact congrArg some ((algebraMap F E).injective hadd)
  -- The set of line slopes in E has size q + 1
  let lineSlopes : Finset E := Finset.univ.image lineSlope
  have hlineSlopes_card : lineSlopes.card = q + 1 := by
    rw [Finset.card_image_of_injective _ hlineSlope_inj, Finset.card_univ, Fintype.card_option, ZMod.card]
  -- Pick one reserved slope lamRes ∉ lineSlopes
  have hres_ex : ∃ lamRes : E, lamRes ∉ lineSlopes := by
    have hlt : lineSlopes.card < (Finset.univ : Finset E).card := by
      rw [hlineSlopes_card, Finset.card_univ, hE_card]
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx⟩
  obtain ⟨lamRes, hlamRes⟩ := hres_ex
  -- For each d : D, assign a bijection e_d : {p // p ∈ M d} ≃ Option F
  have he_ex : ∀ d : D, Nonempty ({p // p ∈ M d} ≃ Option F) := by
    intro d
    apply Fintype.card_eq.mp
    rw [Fintype.card_coe, hcard d, Fintype.card_option, ZMod.card]
  let e : ∀ d : D, {p // p ∈ M d} ≃ Option F := fun d => Classical.choice (he_ex d)
  -- For each d : D, build an injective slope map lam d : B → E agreeing with lineSlope on matched b's and avoiding lamRes
  let matchedB (d : D) : Finset B := (M d).image Prod.fst
  have hlam_ex : ∀ d : D, ∃ lam : B → E,
      Function.Injective lam ∧
      (∀ b, lam b ≠ lamRes) ∧
      (∀ (b : B) (y : Y) (h : (b, y) ∈ M d), lam b = lineSlope (e d ⟨(b, y), h⟩)) := by
    intro d
    -- Available unused slopes outside lineSlopes ∪ {lamRes}
    let avail : Finset E := Finset.univ \ (insert lamRes lineSlopes)
    let unmatched : Finset B := Finset.univ \ matchedB d
    have hunm_le : unmatched.card ≤ avail.card := by
      have h1 : unmatched.card ≤ Fintype.card B := Finset.card_le_univ unmatched
      have h2 : (insert lamRes lineSlopes).card = q + 2 := by
        rw [Finset.card_insert_of_notMem hlamRes, hlineSlopes_card]
      have h3 : avail.card = q ^ r - (q + 2) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hE_card, h2]
      omega
    obtain ⟨g, hg_inj⟩ := Function.Embedding.nonempty_of_card_le (α := {b // b ∈ unmatched}) (β := {x // x ∈ avail})
      (by simpa [Fintype.card_coe] using hunm_le)
    -- Define lam d b
    let lam : B → E := fun b =>
      if h : ∃ y, (b, y) ∈ M d then
        lineSlope (e d ⟨(b, h.choose), h.choose_spec⟩)
      else
        (g ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [matchedB, Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]
          exact h⟩⟩).1
    have hlam_matched : ∀ (b : B) (y : Y) (h : (b, y) ∈ M d), lam b = lineSlope (e d ⟨(b, y), h⟩) := by
      intro b y h
      have hex : ∃ y', (b, y') ∈ M d := ⟨y, h⟩
      simp only [lam, dif_pos hex]
      have hy : hex.choose = y := hright d b hex.choose y hex.choose_spec h
      congr 1; ext; simp [hy]
    have hlam_unm : ∀ b, ¬ (∃ y, (b, y) ∈ M d) → lam b ∈ avail := by
      intro b hb
      simp only [lam, dif_neg hb]
      exact (g _).2
    refine ⟨lam, ?_, ?_, hlam_matched⟩
    · intro b1 b2 hEq
      by_cases h1 : ∃ y, (b1, y) ∈ M d <;> by_cases h2 : ∃ y, (b2, y) ∈ M d
      · obtain ⟨y1, hy1⟩ := h1; obtain ⟨y2, hy2⟩ := h2
        rw [hlam_matched b1 y1 hy1, hlam_matched b2 y2 hy2] at hEq
        have heq_p := (e d).injective (hlineSlope_inj hEq)
        exact congrArg (fun x => x.1.1) heq_p
      · obtain ⟨y1, hy1⟩ := h1
        rw [hlam_matched b1 y1 hy1] at hEq
        have hmem := hlam_unm b2 h2
        rw [← hEq] at hmem
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert, lineSlopes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        exact False.elim (hmem (Or.inr ⟨_, rfl⟩))
      · obtain ⟨y2, hy2⟩ := h2
        rw [hlam_matched b2 y2 hy2] at hEq
        have hmem := hlam_unm b1 h1
        rw [hEq] at hmem
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert, lineSlopes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        exact False.elim (hmem (Or.inr ⟨_, rfl⟩))
      · simp only [lam, dif_neg h1, dif_neg h2] at hEq
        have hsub : g ⟨b1, _⟩ = g ⟨b2, _⟩ := Subtype.ext hEq
        exact congrArg Subtype.val (hg_inj hsub)
    · intro b
      by_cases hb : ∃ y, (b, y) ∈ M d
      · obtain ⟨y, hy⟩ := hb
        rw [hlam_matched b y hy]
        intro hEq
        apply hlamRes
        rw [← hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hmem := hlam_unm b hb
        simp only [avail, Finset.mem_sdiff, Finset.mem_insert] at hmem
        intro hEq
        exact hmem.2 (Or.inl hEq)
  let lam : D → B → E := fun d => (hlam_ex d).choose
  have hlam_inj : ∀ d, Function.Injective (lam d) := fun d => (hlam_ex d).choose_spec.1
  have hlam_ne_res : ∀ d b, lam d b ≠ lamRes := fun d => (hlam_ex d).choose_spec.2.1
  have hlam_match : ∀ d b y (h : (b, y) ∈ M d), lam d b = lineSlope (e d ⟨(b, y), h⟩) :=
    fun d => (hlam_ex d).choose_spec.2.2

  -- Vector spaces HCU, HCX, HCW, V = Dual F HCW (using reducible abbrevs so simp sees Prod/Pi)
  haveI : FiniteDimensional F E := inferInstance
  haveI : FiniteDimensional F (HCU B E) := inferInstance
  haveI : FiniteDimensional F (HCX D B E) := inferInstance
  haveI : FiniteDimensional F (HCW D B E) := inferInstance
  let V := Module.Dual F (HCW D B E)
  haveI : FiniteDimensional F V := inferInstance
  let h : ℕ := finrank F (HCX D B E)
  have hh_pos : 1 ≤ h := by
    have hE_rank : 1 ≤ finrank F E := Module.finrank_pos
    have hU_rank : 1 ≤ finrank F (HCU B E) := by
      rw [Module.finrank_prod]; omega
    have hX_rank : finrank F (HCX D B E) = Fintype.card D * finrank F (HCU B E) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hD_pos : 1 ≤ Fintype.card D := Fintype.card_pos
    change 1 ≤ finrank F (HCX D B E)
    rw [hX_rank]
    exact Nat.mul_pos hD_pos hU_rank
  have hW_rank : finrank F (HCW D B E) = 2 * h := by
    change finrank F (HCX D B E × HCX D B E) = 2 * finrank F (HCX D B E)
    rw [Module.finrank_prod]; omega
  have hV_rank : finrank F V = 2 * h := by
    rw [Subspace.dual_finrank_eq, hW_rank]

  -- Subspaces D_b ⊆ HCW D B E of dimension h
  let gB (b : B) : HCX D B E →ₗ[F] HCW D B E :=
    { toFun := fun x => (x, fun d => (lam d b * (x d).1, fun i => lam d b * (x d).2 i))
      map_add' := fun x y => by
        refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_))
        · change lam d b * ((x d).1 + (y d).1) = lam d b * (x d).1 + lam d b * (y d).1; ring
        · change lam d b * ((x d).2 i + (y d).2 i) = lam d b * (x d).2 i + lam d b * (y d).2 i; ring
      map_smul' := fun c x => by
        refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_))
        · change lam d b * (c • (x d).1) = c • (lam d b * (x d).1)
          simp only [Algebra.smul_def]; ring
        · change lam d b * (c • (x d).2 i) = c • (lam d b * (x d).2 i)
          simp only [Algebra.smul_def]; ring }
  have hgB_inj : ∀ b, Function.Injective (gB b) := fun b x y hEq => congrArg Prod.fst hEq
  let Db (b : B) : Submodule F (HCW D B E) := LinearMap.range (gB b)
  have hDb_rank : ∀ b, finrank F (Db b) = h := fun b =>
    LinearMap.finrank_range_of_inj (hgB_inj b)
  have hDb_disj : ∀ b b', b ≠ b' → Db b ⊓ Db b' = ⊥ := by
    intro b b' hne
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, z⟩ ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    have hx12 : x1 = x2 := (congrArg Prod.fst hx1).trans (congrArg Prod.fst hx2).symm
    subst hx12
    have hz := (congrArg Prod.snd hx1).trans (congrArg Prod.snd hx2).symm
    have hx0 : x1 = 0 := by
      funext d
      have hzd := congrFun hz d
      have hlam_ne : lam d b ≠ lam d b' := fun heq => hne (hlam_inj d heq)
      have hsub_ne : lam d b - lam d b' ≠ 0 := sub_ne_zero.mpr hlam_ne
      ext
      · have h1 : lam d b * (x1 d).1 = lam d b' * (x1 d).1 := congrArg Prod.fst hzd
        have : (lam d b - lam d b') * (x1 d).1 = 0 := by rw [sub_mul, h1, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hsub_ne
      · rename_i i
        have h2 : lam d b * (x1 d).2 i = lam d b' * (x1 d).2 i := congrFun (congrArg Prod.snd hzd) i
        have : (lam d b - lam d b') * (x1 d).2 i = 0 := by rw [sub_mul, h2, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hsub_ne
    subst hx0
    rw [← hx1]
    refine Prod.ext rfl (funext fun d => Prod.ext ?_ (funext fun i => ?_)) <;> simp [gB]

  -- Block maps T_y d and vectors e_y d for each y : Y
  let blockData (y : Y) (d : D) : (HCU B E →ₗ[F] HCU B E) × HCU B E :=
    if hy : ∃ b, (b, y) ∈ M d then
      let b := hy.choose
      let hby : (b, y) ∈ M d := hy.choose_spec
      let w : E := (linePair (e d ⟨(b, y), hby⟩)).1
      have hw : w ≠ 0 := hline_fst_ne _
      let f : E →ₗ[F] F := (exists_functional_eq_one hw).choose
      let T : HCU B E →ₗ[F] HCU B E :=
        { toFun := fun u =>
            ( lam d b * u.1 + ∑ i : B, (u.2 i - u.1),
              fun i => lam d i * u.2 i +
                if i = b then (u.1 - algebraMap F E (f u.1) * w)
                else (lam d b - lam d i) * u.1 )
          map_add' := fun u1 u2 => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
              have hsum : ∑ i : B, (u1.2 i + u2.2 i - (u1.1 + u2.1)) =
                  (∑ i : B, (u1.2 i - u1.1)) + ∑ i : B, (u2.2 i - u2.1) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsum]; ring
            · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
              split_ifs <;> ring
          map_smul' := fun c u => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lam d b * (c • u.1) + ∑ i : B, (c • u.2 i - c • u.1) =
                c • (lam d b * u.1 + ∑ i : B, (u.2 i - u.1))
              simp only [Algebra.smul_def, mul_add]
              congr 1
              · ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
            · change lam d i * (c • u.2 i) +
                  (if i = b then (c • u.1 - algebraMap F E (f (c • u.1)) * w)
                   else (lam d b - lam d i) * (c • u.1)) =
                c • (lam d i * u.2 i +
                  if i = b then (u.1 - algebraMap F E (f u.1) * w)
                  else (lam d b - lam d i) * u.1)
              simp only [LinearMap.map_smul, smul_eq_mul, map_mul]
              simp only [Algebra.smul_def]
              split_ifs <;> ring }
      (T, (0, Pi.single b w))
    else
      let T : HCU B E →ₗ[F] HCU B E :=
        { toFun := fun u => (lamRes * u.1, fun i => lamRes * u.2 i)
          map_add' := fun u1 u2 => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lamRes * (u1.1 + u2.1) = lamRes * u1.1 + lamRes * u2.1; ring
            · change lamRes * (u1.2 i + u2.2 i) = lamRes * u1.2 i + lamRes * u2.2 i; ring
          map_smul' := fun c u => by
            refine Prod.ext ?_ (funext fun i => ?_)
            · change lamRes * (c • u.1) = c • (lamRes * u.1)
              simp only [Algebra.smul_def]; ring
            · change lamRes * (c • u.2 i) = c • (lamRes * u.2 i)
              simp only [Algebra.smul_def]; ring }
      (T, (1, 0))

  have hed_ne : ∀ y d, (blockData y d).2 ≠ 0 := by
    intro y d
    simp only [blockData]
    split_ifs with hy
    · intro h0
      have h2 := congrFun (congrArg Prod.snd h0) hy.choose
      simp only [Prod.snd_zero, Pi.zero_apply, Pi.single_eq_same] at h2
      exact hline_fst_ne _ h2
    · intro h0
      have h1 := congrArg Prod.fst h0
      simp only [Prod.fst_zero, one_ne_zero] at h1

  let gY (y : Y) : (HCX D B E × F) →ₗ[F] HCW D B E :=
    { toFun := fun xc => (xc.1, fun d => (blockData y d).1 (xc.1 d) + xc.2 • (blockData y d).2)
      map_add' := fun a b =>
        Prod.ext rfl (funext fun d => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul]
          abel)
      map_smul' := fun c a =>
        Prod.ext rfl (funext fun d => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
            map_smul, smul_add, smul_eq_mul, mul_smul]) }
  have hgY_inj : ∀ y, Function.Injective (gY y) := by
    intro y ⟨x1, c1⟩ ⟨x2, c2⟩ hEq
    have hx : x1 = x2 := congrArg Prod.fst hEq
    subst hx
    have hz := congrArg Prod.snd hEq
    obtain ⟨d0⟩ := ‹Nonempty D›
    have hzd := congrFun hz d0
    dsimp only [gY, LinearMap.coe_mk, AddHom.coe_mk] at hzd
    have hsmul : c1 • (blockData y d0).2 = c2 • (blockData y d0).2 := add_left_cancel hzd
    have hsub : (c1 - c2) • (blockData y d0).2 = 0 := by rw [sub_smul, hsmul, sub_self]
    have hc : c1 - c2 = 0 := (smul_eq_zero.mp hsub).resolve_right (hed_ne y d0)
    exact Prod.ext rfl (sub_eq_zero.mp hc)
  let D'y (y : Y) : Submodule F (HCW D B E) := LinearMap.range (gY y)
  have hD'y_rank : ∀ y, finrank F (D'y y) = h + 1 := by
    intro y
    rw [LinearMap.finrank_range_of_inj (hgY_inj y), Module.finrank_prod, Module.finrank_self]

  -- Dual annihilators P b and R y
  let P (b : B) : Submodule F V := (Db b).dualAnnihilator
  let R (y : Y) : Submodule F V := (D'y y).dualAnnihilator

  have hP_rank : ∀ b, finrank F (P b) = h := by
    intro b
    change finrank F (Db b).dualAnnihilator = h
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Db b)
    rw [hDb_rank b, hW_rank] at hsum
    omega
  have hR_rank : ∀ y, finrank F (R y) = h - 1 := by
    intro y
    change finrank F (D'y y).dualAnnihilator = h - 1
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (D'y y)
    rw [hD'y_rank y, hW_rank] at hsum
    omega
  have hP_sup : ∀ b b', b ≠ b' → P b ⊔ P b' = ⊤ := by
    intro b b' hne
    change (Db b).dualAnnihilator ⊔ (Db b').dualAnnihilator = ⊤
    rw [← Subspace.dualAnnihilator_inf_eq, hDb_disj b b' hne, Submodule.dualAnnihilator_bot]

  -- Key intersection characterization: for (b, y) ∈ M d, Db b ⊓ D'y y ⊆ F • constVec d w z
  let constVec (d : D) (w z : E) : HCW D B E :=
    (Pi.single d (w, fun _ => w), Pi.single d (z, fun _ => z))
  have hconst_add : ∀ d w1 z1 w2 z2,
      constVec d (w1 + w2) (z1 + z2) = constVec d w1 z1 + constVec d w2 z2 := by
    intro d w1 z1 w2 z2
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'; simp only [constVec, Prod.fst_add, Pi.add_apply, Pi.single_eq_same]; rfl
      · simp [constVec, hd']
    · by_cases hd' : d' = d
      · subst d'; simp only [constVec, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]; rfl
      · simp [constVec, hd']
  have hconst_smul : ∀ d (c : F) w z,
      constVec d (algebraMap F E c * w) (algebraMap F E c * z) = c • constVec d w z := by
    intro d c w z
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Prod.smul_fst, Pi.smul_apply, Pi.single_eq_same]
        refine Prod.ext (by simp [Algebra.smul_def]) (funext fun _ => by simp [Algebra.smul_def])
      · simp [constVec, hd']
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same]
        refine Prod.ext (by simp [Algebra.smul_def]) (funext fun _ => by simp [Algebra.smul_def])
      · simp [constVec, hd']

  have hinter : ∀ d b y (hby : (b, y) ∈ M d),
      ∀ v ∈ Db b ⊓ D'y y,
        ∃ α : F, v = α • constVec d (linePair (e d ⟨(b, y), hby⟩)).1 (linePair (e d ⟨(b, y), hby⟩)).2 := by
    intro d b y hby ⟨x, z⟩ ⟨⟨x1, hx1⟩, ⟨⟨x2, c⟩, hx2⟩⟩
    have hx12 : x1 = x2 := (congrArg Prod.fst hx1).trans (congrArg Prod.fst hx2).symm
    subst hx12
    have hx_eq : x1 = x := congrArg Prod.fst hx1
    subst x1
    have hz1 : z = fun d' => (lam d' b * (x d').1, fun i => lam d' b * (x d').2 i) :=
      (congrArg Prod.snd hx1).symm
    have hz2 : z = fun d' => (blockData y d').1 (x d') + c • (blockData y d').2 :=
      (congrArg Prod.snd hx2).symm
    have hEq_all : ∀ d' : D,
        (blockData y d').1 (x d') + c • (blockData y d').2 =
          (lam d' b * (x d').1, fun i => lam d' b * (x d').2 i) :=
      fun d' => congrFun (hz2.symm.trans hz1) d'
    -- First analyze block d itself
    have hyd : ∃ b0, (b0, y) ∈ M d := ⟨b, hby⟩
    have hb_eq : hyd.choose = b := hleft d hyd.choose b y hyd.choose_spec hby
    let w : E := (linePair (e d ⟨(b, y), hby⟩)).1
    let z0 : E := (linePair (e d ⟨(b, y), hby⟩)).2
    have hw : w ≠ 0 := hline_fst_ne _
    have hlam_d : lam d b = z0 / w := hlam_match d b y hby
    have hlam_mul_w : lam d b * w = z0 := by rw [hlam_d, div_mul_cancel₀ _ hw]
    -- Extract coordinate equations at block d
    have hd_eq := hEq_all d
    simp only [blockData, dif_pos hyd] at hd_eq
    -- Let f be the chosen functional for hyd
    have hbd_eq : hyd.choose = b := hb_eq
    have hpair_eq : linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩) = (w, z0) := by
      congr 1; congr 1; ext <;> simp [hbd_eq]
    have hw_eq : (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1 = w := congrArg Prod.fst hpair_eq
    let f : E →ₗ[F] F := (exists_functional_eq_one (hline_fst_ne (e d ⟨(hyd.choose, y), hyd.choose_spec⟩))).choose
    have hfw : f w = 1 := by
      rw [← hw_eq]
      exact (exists_functional_eq_one (hline_fst_ne (e d ⟨(hyd.choose, y), hyd.choose_spec⟩))).choose_spec
    -- Coordinate b at block d gives: x_* - f(x_*) * w + c * w = 0
    have hcoord_b : (x d).1 - algebraMap F E (f (x d).1) * w + algebraMap F E c * w = 0 := by
      have h2 := congrFun (congrArg Prod.snd hd_eq) b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply] at h2
      have hif : (if b = hyd.choose then (x d).1 - algebraMap F E (f (x d).1) * (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1
          else (lam d hyd.choose - lam d b) * (x d).1) = (x d).1 - algebraMap F E (f (x d).1) * w := by
        rw [if_pos hbd_eq.symm, hw_eq]
      have hsing : Pi.single (M := fun _ : B => E) hyd.choose (linePair (e d ⟨(hyd.choose, y), hyd.choose_spec⟩)).1 b = w := by
        rw [hw_eq, hbd_eq, Pi.single_eq_same]
      rw [hif, hsing, Algebra.smul_def] at h2
      linear_combination h2
    -- Apply f to hcoord_b to get c = 0
    have hc0 : c = 0 := by
      have hf_eq := congrArg f hcoord_b
      rw [map_zero, map_add, map_sub] at hf_eq
      have hsm1 : f (algebraMap F E (f (x d).1) * w) = f (x d).1 := by
        rw [← Algebra.smul_def, map_smul, hfw, smul_eq_mul, mul_one]
      have hsm2 : f (algebraMap F E c * w) = c := by
        rw [← Algebra.smul_def, map_smul, hfw, smul_eq_mul, mul_one]
      rw [hsm1, hsm2, sub_self, zero_add] at hf_eq
      exact hf_eq
    subst hc0
    -- So (x d).1 = α • w where α = f (x d).1
    let α : F := f (x d).1
    have hxd1 : (x d).1 = algebraMap F E α * w := by
      simp only [map_zero, zero_mul, add_zero] at hcoord_b
      exact sub_eq_zero.mp hcoord_b
    -- For i ≠ b, coordinate i at block d gives (x d).2 i = (x d).1
    have hxd2_ne : ∀ i, i ≠ b → (x d).2 i = (x d).1 := by
      intro i hi
      have h2 := congrFun (congrArg Prod.snd hd_eq) i
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at h2
      have hne_ch : i ≠ hyd.choose := by rw [hbd_eq]; exact hi
      rw [if_neg hne_ch, hbd_eq] at h2
      have hdiff : (lam d b - lam d i) * ((x d).1 - (x d).2 i) = 0 := by linear_combination h2
      have hne_lam : lam d b - lam d i ≠ 0 := sub_ne_zero.mpr (fun heq => hi (hlam_inj d heq).symm)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne_lam)).symm
    -- Central coordinate at block d gives (x d).2 b = (x d).1
    have hxd2_b : (x d).2 b = (x d).1 := by
      have h1 := congrArg Prod.fst hd_eq
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at h1
      rw [hbd_eq] at h1
      have hsum0 : ∑ i : B, ((x d).2 i - (x d).1) = 0 := by linear_combination h1
      have hsingle : ∑ i : B, ((x d).2 i - (x d).1) = (x d).2 b - (x d).1 := by
        rw [Finset.sum_eq_single b]
        · intro i _ hi; rw [hxd2_ne i hi, sub_self]
        · intro hb'; exact absurd (Finset.mem_univ b) hb'
      rw [hsingle] at hsum0
      exact sub_eq_zero.mp hsum0
    have hxd2 : ∀ i, (x d).2 i = algebraMap F E α * w := by
      intro i
      by_cases hi : i = b
      · rw [hi, hxd2_b, hxd1]
      · rw [hxd2_ne i hi, hxd1]
    -- Now show x d' = 0 for all d' ≠ d
    have hxd'_zero : ∀ d', d' ≠ d → x d' = 0 := by
      intro d' hd'
      have hd'_eq := hEq_all d'
      simp only [zero_smul, add_zero] at hd'_eq
      simp only [blockData] at hd'_eq
      split_ifs at hd'_eq with hy'
      · -- y is matched to b' ≠ b at d'
        let b' := hy'.choose
        have hb'y : (b', y) ∈ M d' := hy'.choose_spec
        have hbb' : b' ≠ b := by
          intro heq
          rw [heq] at hb'y
          exact hd' (hdisj d' d (b, y) hb'y hby)
        -- Coordinate b gives (lam d' b' - lam d' b) * (x d').1 = 0 => (x d').1 = 0
        have hx1_0 : (x d').1 = 0 := by
          have h2 := congrFun (congrArg Prod.snd hd'_eq) b
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          rw [if_neg hbb'.symm] at h2
          have hprod : (lam d' b' - lam d' b) * (x d').1 = 0 := by linear_combination h2
          have hne_lam : lam d' b' - lam d' b ≠ 0 := sub_ne_zero.mpr (fun heq => hbb' (hlam_inj d' heq))
          exact (mul_eq_zero.mp hprod).resolve_left hne_lam
        -- Other coordinates i ≠ b give (lam d' i - lam d' b) * (x d').2 i = 0 => (x d').2 i = 0
        have hx2_ne : ∀ i, i ≠ b → (x d').2 i = 0 := by
          intro i hi
          have h2 := congrFun (congrArg Prod.snd hd'_eq) i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          rw [hx1_0, map_zero, map_zero, zero_mul, sub_zero, mul_zero, ite_self, add_zero] at h2
          have hprod : (lam d' i - lam d' b) * (x d').2 i = 0 := by linear_combination h2
          have hne_lam : lam d' i - lam d' b ≠ 0 := sub_ne_zero.mpr (fun heq => hi (hlam_inj d' heq))
          exact (mul_eq_zero.mp hprod).resolve_left hne_lam
        -- Central coordinate gives (x d').2 b = 0
        have hx2_b : (x d').2 b = 0 := by
          have h1 := congrArg Prod.fst hd'_eq
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hx1_0, mul_zero, zero_add] at h1
          have hsum0 : ∑ i : B, ((x d').2 i - 0) = 0 := by simpa using h1
          have hsingle : ∑ i : B, ((x d').2 i - 0) = (x d').2 b := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro i _ hi; simp [hx2_ne i hi]
            · intro hb'; exact absurd (Finset.mem_univ b) hb'
          rw [hsingle] at hsum0
          exact hsum0
        ext
        · exact hx1_0
        · rename_i i
          by_cases hi : i = b
          · rw [hi, hx2_b]; rfl
          · rw [hx2_ne i hi]; rfl
      · -- Unmatched block: lamRes ≠ lam d' b forces x d' = 0 directly
        have hne_lam : lamRes - lam d' b ≠ 0 := sub_ne_zero.mpr (hlam_ne_res d' b).symm
        ext
        · have h1 := congrArg Prod.fst hd'_eq
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h1
          have : (lamRes - lam d' b) * (x d').1 = 0 := by linear_combination h1
          exact (mul_eq_zero.mp this).resolve_left hne_lam
        · rename_i i
          have h2 := congrFun (congrArg Prod.snd hd'_eq) i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h2
          have : (lamRes - lam d' b) * (x d').2 i = 0 := by linear_combination h2
          exact (mul_eq_zero.mp this).resolve_left hne_lam
    -- Assemble (x, z) = α • constVec d w z0
    refine ⟨α, ?_⟩
    rw [hz1, ← hconst_smul]
    refine Prod.ext (funext fun d' => ?_) (funext fun d' => ?_)
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Pi.single_eq_same]
        exact Prod.ext hxd1 (funext hxd2)
      · simp [constVec, hd', hxd'_zero d' hd']
    · by_cases hd' : d' = d
      · subst d'
        simp only [constVec, Pi.single_eq_same]
        refine Prod.ext ?_ (funext fun i => ?_)
        · dsimp only; rw [hxd1]
          calc lam d b * (algebraMap F E α * w) = algebraMap F E α * (lam d b * w) := by ring
            _ = algebraMap F E α * z0 := by rw [hlam_mul_w]
        · dsimp only; rw [hxd2 i]
          calc lam d b * (algebraMap F E α * w) = algebraMap F E α * (lam d b * w) := by ring
            _ = algebraMap F E α * z0 := by rw [hlam_mul_w]
      · simp only [constVec, Pi.single_eq_of_ne hd', hxd'_zero d' hd']
        refine Prod.ext (by simp) (funext fun _ => by simp)

  -- Finally prove the covering property for every d : D and ϕ : V
  have hcover : ∀ d : D, ∀ ϕ : V, ∃ p ∈ M d, ϕ ∈ P p.1 ⊔ R p.2 := by
    intro d ϕ
    -- Consider the F-linear map L : F × F →ₗ[F] HCW D B E sending (u, v) ↦ constVec d (u + θ * v) v
    let planeMap : (F × F) →ₗ[F] HCW D B E :=
      { toFun := fun uv => constVec d (algebraMap F E uv.1 + θ * algebraMap F E uv.2) (algebraMap F E uv.2)
        map_add' := fun a b => by
          rw [← hconst_add]
          congr 1
          · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
          · simp only [Prod.snd_add, map_add]
        map_smul' := fun c a => by
          rw [RingHom.id_apply, ← hconst_smul]
          congr 1
          · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, map_mul] }
    -- ϕ ∘ planeMap : F × F →ₗ[F] F has nontrivial kernel since finrank(F × F) = 2 > 1 = finrank F
    let ψ : (F × F) →ₗ[F] F := ϕ.comp planeMap
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective ψ := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod, Module.finrank_self] at hle
      omega
    obtain ⟨uv, huv_ker, huv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hψ0 : ϕ (planeMap uv) = 0 := huv_ker
    -- Express planeMap uv as a nonzero scalar multiple of constVec d (linePair o).1 (linePair o).2
    have ho_ex : ∃ o : Option F, ϕ (constVec d (linePair o).1 (linePair o).2) = 0 := by
      by_cases hv0 : uv.2 = 0
      · have hu0 : uv.1 ≠ 0 := fun hu => huv_ne (Prod.ext hu hv0)
        refine ⟨none, ?_⟩
        have hpm : planeMap uv = uv.1 • constVec d (linePair none).1 (linePair none).2 := by
          rw [← hconst_smul]
          simp [planeMap, linePair, hv0]
        rw [hpm, map_smul, smul_eq_mul] at hψ0
        exact (mul_eq_zero.mp hψ0).resolve_left hu0
      · refine ⟨some (uv.1 * uv.2⁻¹), ?_⟩
        have hpm : planeMap uv = uv.2 • constVec d (linePair (some (uv.1 * uv.2⁻¹))).1 (linePair (some (uv.1 * uv.2⁻¹))).2 := by
          rw [← hconst_smul]
          dsimp only [planeMap, LinearMap.coe_mk, AddHom.coe_mk, linePair]
          rw [map_mul, map_inv₀, mul_one]
          congr 1
          have hinv : algebraMap F E uv.2 ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hv0
          calc algebraMap F E uv.1 + θ * algebraMap F E uv.2
              = algebraMap F E uv.2 * θ + algebraMap F E uv.1 * (algebraMap F E uv.2 * (algebraMap F E uv.2)⁻¹) := by
                  rw [mul_inv_cancel₀ hinv, mul_one]; ring
            _ = algebraMap F E uv.2 * (θ + algebraMap F E uv.1 * (algebraMap F E uv.2)⁻¹) := by ring
        rw [hpm, map_smul, smul_eq_mul] at hψ0
        exact (mul_eq_zero.mp hψ0).resolve_left hv0
    obtain ⟨o, ho0⟩ := ho_ex
    let p := (e d).symm o
    refine ⟨p.1, p.2, ?_⟩
    change ϕ ∈ (Db p.1.1).dualAnnihilator ⊔ (D'y p.1.2).dualAnnihilator
    rw [← Subspace.dualAnnihilator_inf_eq, Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨α, rfl⟩ := hinter d p.1.1 p.1.2 p.2 v hv
    have hep : e d ⟨(p.1.1, p.1.2), p.2⟩ = o := (e d).apply_symm_apply o
    rw [hep, map_smul, ho0, smul_zero]

  exact ⟨V, inferInstance, inferInstance, inferInstance, h, P, R, hh_pos, hV_rank, hP_rank, hR_rank, hP_sup, hcover⟩

end AutocorrRulers.HyperplaneCover
