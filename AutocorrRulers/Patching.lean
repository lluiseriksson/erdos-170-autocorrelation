import AutocorrRulers.FoldingAndPatching

/-!
# Coordinate Folding and Erdős–Gál Exceptional-Band Patching

Completes Section 3:
1. `fold_cyclic_coord`: removes one cyclic factor `ZMod h` (`h ≥ 2`).
2. `fold_list_cyclic`: removes any finite list of cyclic factors `hs` (`∀ h ∈ hs, 2 ≤ h`).
3. `patch_exceptional_distances`: completes an almost-complete unlabeled set `S' ⊆ [n']`
   into a complete restricted sparse ruler `A ⊆ {0, ..., N}` of span `N > L` satisfying (6).
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.CarryFolding AutocorrRulers.FoldingAndPatching

namespace AutocorrRulers.Patching

/-- Single cyclic coordinate folding: removes one `ZMod h` (`h ≥ 2`) from `G' × ZMod h`. -/
theorem fold_cyclic_coord
    {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (n h : ℕ) [NeZero h] (hn : 2 ≤ n) (hh : 2 ≤ h)
    (S : Finset (ℕ × (G' × ZMod h))) (hS_lt : ∀ x ∈ S, x.1 < n)
    (Eold : Finset (ℕ × (G' × ZMod h)))
    (hE_cov : ∀ d < n, ∀ g : G', ∀ s : ZMod h, (d, (g, s)) ∉ Eold → IsMeasured S d (g, s))
    (η : ℝ) (hη : 0 < η) :
    ∃ (n' : ℕ) (S' : Finset (ℕ × G')) (Enew : Finset (ℕ × G')),
      2 * n ≤ n' ∧
      (∀ x ∈ S', x.1 < n') ∧
      (∀ d < n', ∀ g : G', (d, g) ∉ Enew → IsMeasured S' d g) ∧
      ((S'.card : ℝ) / Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (1 + η) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)))) ∧
      ((Enew.card : ℝ) / ((n' : ℝ) * (Fintype.card G' : ℝ)) ≤
        (Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) + η + 1 / (n : ℝ)) := by
  classical
  obtain ⟨v, P, Good, c, hv_pos, hP_lt, hP_card, hGood_lt, hBad_card, hP_rep, hGood_sync⟩ :=
    lemma3_carry_basis η hη 0
  let n' := n * v * h
  have hn'_ge : 2 * n ≤ n' := by
    have : 2 ≤ v * h := by nlinarith
    calc 2 * n = n * 2 := by ring
      _ ≤ n * (v * h) := Nat.mul_le_mul_left n this
      _ = n * v * h := by ring
  let liftFn : (ℕ × (G' × ZMod h)) × ℕ → ℕ × G' :=
    fun p => (h * (v * p.1.1 + p.2) + p.1.2.2.val, p.1.2.1)
  let S' : Finset (ℕ × G') := (S ×ˢ P).image liftFn
  have hS'_lt : ∀ x ∈ S', x.1 < n' := by
    intro x hx
    obtain ⟨⟨⟨i, ⟨g, t⟩⟩, u⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi, hu⟩ := Finset.mem_product.mp hmem
    have hi_lt : i < n := hS_lt _ hi
    have hu_lt : u < v := hP_lt _ hu
    have ht_lt : t.val < h := ZMod.val_lt t
    have hv_lt : v * i + u < v * n := by
      have h1 : i + 1 ≤ n := hi_lt
      calc v * i + u < v * i + v := Nat.add_lt_add_left hu_lt _
        _ = v * (i + 1) := by ring
        _ ≤ v * n := Nat.mul_le_mul_left v h1
    change h * (v * i + u) + t.val < n * v * h
    have hmul : h * (v * i + u) + t.val < h * (v * n) := by
      have h1 : v * i + u + 1 ≤ v * n := hv_lt
      calc h * (v * i + u) + t.val < h * (v * i + u) + h := Nat.add_lt_add_left ht_lt _
        _ = h * (v * i + u + 1) := by ring
        _ ≤ h * (v * n) := Nat.mul_le_mul_left h h1
    have hcomm : h * (v * n) = n * v * h := by ring
    omega
  -- Define Enew as the union of three explicit exceptional subsets of (Finset.range n') ×ˢ Finset.univ:
  --   E1: terminal band j = n - 1
  --   E2: bad r ∉ Good
  --   E3: j < n - 1, r ∈ Good, and requested old target (j + c(r, false), (g, s)) ∈ Eold
  let allTargets : Finset (ℕ × G') := Finset.range n' ×ˢ Finset.univ
  let E1 : Finset (ℕ × G') := allTargets.filter (fun p => p.1 / (h * v) = n - 1)
  let E2 : Finset (ℕ × G') := allTargets.filter (fun p => (p.1 / h) % v ∉ Good)
  let E3 : Finset (ℕ × G') := allTargets.filter (fun p =>
    let j := p.1 / (h * v)
    let r := (p.1 / h) % v
    let s : ZMod h := ((p.1 % h : ℕ) : ZMod h)
    j < n - 1 ∧ r ∈ Good ∧ (j + (if c r false then 1 else 0), (p.2, s)) ∈ Eold)
  let Enew : Finset (ℕ × G') := E1 ∪ (E2 ∪ E3)
  refine ⟨n', S', Enew, hn'_ge, hS'_lt, ?_, ?_, ?_⟩
  · -- Coverage outside Enew
    intro d' hd' g hnotE
    have hmem_all : (d', g) ∈ allTargets :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd', Finset.mem_univ g⟩
    let s_nat := d' % h
    let q_h := d' / h
    let r := q_h % v
    let j := d' / (h * v)
    have hs_lt : s_nat < h := Nat.mod_lt d' (by omega)
    have hr_lt : r < v := Nat.mod_lt q_h (by omega)
    have hj_eq : j = q_h / v := by simp [j, q_h, Nat.div_div_eq_div_mul]
    have hd'_decomp : d' = h * (v * j + r) + s_nat := by
      have h1 : q_h = v * j + r := by
        rw [hj_eq, mul_comm]; exact (Nat.div_add_mod' q_h v).symm
      have h2 : d' = h * q_h + s_nat := by
        rw [mul_comm]; exact (Nat.div_add_mod' d' h).symm
      rw [h2, h1]
    have hj_lt_n : j < n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < h * v)]
      have : n' = n * (h * v) := by simp [n']; ring
      omega
    have hnot1 : j ≠ n - 1 := by
      intro heq
      exact hnotE (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem_all, heq⟩))
    have hj_lt : j < n - 1 := by omega
    have hr_good : r ∈ Good := by
      by_contra hng
      exact hnotE (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem_all, hng⟩)))
    let cr : Bool := c r false
    let d_old : ℕ := j + if cr then 1 else 0
    have hd_old_lt : d_old < n := by
      have : (if cr then 1 else 0) ≤ 1 := by split_ifs <;> omega
      dsimp only [d_old]
      omega
    have hnot_old : (d_old, (g, (s_nat : ZMod h))) ∉ Eold := by
      intro hold
      exact hnotE (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hmem_all, hj_lt, hr_good, hold⟩)))
    -- Get witnessing pair in S
    obtain ⟨⟨i1, ⟨g1, t1⟩⟩, hx1, ⟨i2, ⟨g2, t2⟩⟩, hx2, hi_diff, hgs_diff⟩ :=
      hE_cov d_old hd_old_lt g (s_nat : ZMod h) hnot_old
    have hg_diff : g1 - g2 = g := congrArg Prod.fst hgs_diff
    have ht_diff : t1 - t2 = (s_nat : ZMod h) := congrArg Prod.snd hgs_diff
    -- Determine bit e such that (t1.val : ℤ) - t2.val = s_nat - h * e
    have ht_cases : ((t1.val : ℤ) - t2.val = s_nat) ∨ ((t1.val : ℤ) - t2.val = (s_nat : ℤ) - h) := by
      have ht1 : t1.val < h := ZMod.val_lt t1
      have ht2 : t2.val < h := ZMod.val_lt t2
      have hcong : ((t1.val : ℤ) - t2.val : ℤ) ≡ (s_nat : ℤ) [ZMOD (h : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact ht_diff
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hcong
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hcong
      have hk_lt : k < 1 := by nlinarith only [ht1, ht2, hs_lt, hh, hk]
      have hk_gt : -2 < k := by nlinarith only [ht1, ht2, hs_lt, hh, hk]
      have hk_range : k = 0 ∨ k = -1 := by omega
      rcases hk_range with rfl | rfl
      · left; linarith
      · right; linarith
    let e_bit : Bool := decide (t1.val < t2.val)
    have ht_int : (t1.val : ℤ) - t2.val = (s_nat : ℤ) - (if e_bit then (h : ℤ) else 0) := by
      rcases ht_cases with hpos | hneg
      · have hle : ¬ t1.val < t2.val := by omega
        simp only [e_bit, hle, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact hpos
      · have hlt : t1.val < t2.val := by omega
        simp only [e_bit, hlt, decide_true, ↓reduceIte]
        exact hneg
    -- Use Lemma 3 with e_bit and common carry cr!
    obtain ⟨u1, hu1, u2, hu2, hu_diff⟩ := hP_rep r hr_lt e_bit
    have hcarry_eq : c r e_bit = cr := by
      cases e_bit
      · rfl
      · exact (hGood_sync r hr_good).symm
    rw [hcarry_eq] at hu_diff
    refine ⟨liftFn ((i1, (g1, t1)), u1), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx1, hu1⟩),
            liftFn ((i2, (g2, t2)), u2), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx2, hu2⟩), ?_, ?_⟩
    · -- Height difference equals d'
      change (h * (v * i2 + u2) + t2.val) + d' = h * (v * i1 + u1) + t1.val
      zify
      have hi_z : (i1 : ℤ) - i2 = (j : ℤ) + (if cr then 1 else 0) := by
        have h1 : (i2 : ℤ) + (d_old : ℤ) = (i1 : ℤ) := by exact_mod_cast hi_diff
        have hd_eq : (d_old : ℤ) = (j : ℤ) + (if cr then 1 else 0) := by
          dsimp only [d_old]; split_ifs <;> simp
        linarith
      have hd'_z : (d' : ℤ) = (h : ℤ) * ((v : ℤ) * j + r) + s_nat := by exact_mod_cast hd'_decomp
      rw [hd'_z]
      have hkey : ((h : ℤ) * ((v : ℤ) * i1 + u1) + t1.val) - ((h : ℤ) * ((v : ℤ) * i2 + u2) + t2.val) =
          (h : ℤ) * ((v : ℤ) * ((i1 : ℤ) - i2) + ((u1 : ℤ) - u2)) + ((t1.val : ℤ) - t2.val) := by ring
      rw [hi_z, hu_diff, ht_int] at hkey
      split_ifs at hkey <;> linarith
    · exact hg_diff
  · -- Normalized mark count bound: σ' ≤ (1 + η) * σ
    have hcard_G' : 0 < Fintype.card G' := Fintype.card_pos
    have hcard_prod : (Fintype.card (G' × ZMod h) : ℝ) = (Fintype.card G' : ℝ) * (h : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hS'_le : (S'.card : ℝ) ≤ (S.card : ℝ) * (P.card : ℝ) := by
      have h1 : S'.card ≤ S.card * P.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product])
      exact_mod_cast h1
    have hsqrt_n' : Real.sqrt ((n' : ℝ) * (Fintype.card G' : ℝ)) =
        Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) * Real.sqrt (v : ℝ) := by
      rw [hcard_prod, ← Real.sqrt_mul (by positivity)]
      congr 1
      have hn'_r : (n' : ℝ) = (n : ℝ) * (v : ℝ) * (h : ℝ) := by simp [n']
      rw [hn'_r]; ring
    have hden_pos : 0 < Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt_n', div_le_iff₀ (mul_pos hden_pos hsv_pos)]
    calc (S'.card : ℝ) ≤ (S.card : ℝ) * (P.card : ℝ) := hS'_le
      _ ≤ (S.card : ℝ) * ((1 + η) * Real.sqrt (v : ℝ)) :=
          mul_le_mul_of_nonneg_left hP_card (Nat.cast_nonneg _)
      _ = (1 + η) * ((S.card : ℝ) / Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) *
          (Real.sqrt ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ)) * Real.sqrt (v : ℝ)) := by
          field_simp [hden_pos.ne']
  · -- Exceptional fraction bound: δ' ≤ δ + η + 1 / n
    have hcard_G' : 0 < Fintype.card G' := Fintype.card_pos
    have hcard_prod : (Fintype.card (G' × ZMod h) : ℝ) = (Fintype.card G' : ℝ) * (h : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hEnew_le : Enew.card ≤ E1.card + E2.card + E3.card := by
      calc Enew.card ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
        _ ≤ E1.card + (E2.card + E3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E1.card + E2.card + E3.card := by omega
    -- Bound E1.card ≤ v * h * |G'|
    have hE1_le : E1.card ≤ v * h * Fintype.card G' := by
      let f1 : (ℕ × ℕ) × G' → ℕ × G' := fun p => (h * (v * (n - 1) + p.1.1) + p.1.2, p.2)
      have hsub : E1 ⊆ ((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f1 := by
        intro ⟨d', g⟩ hmem
        have h1 := Finset.mem_filter.mp hmem
        have hj : d' / (h * v) = n - 1 := h1.2
        refine Finset.mem_image.mpr ⟨(((d' / h) % v, d' % h), g),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
            Finset.mem_univ g⟩, ?_⟩
        ext
        · dsimp only [f1]
          have hq : d' / h = v * (d' / (h * v)) + (d' / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d' / h) v).symm
          have hd : d' = h * (d' / h) + d' % h := by
            rw [mul_comm h]; exact (Nat.div_add_mod' d' h).symm
          rw [hj] at hq
          rw [← hq, ← hd]
        · rfl
      calc E1.card ≤ (((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f1).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.range v ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).card := Finset.card_image_le
        _ = v * h * Fintype.card G' := by simp [Finset.card_product]
    -- Bound E2.card ≤ n * (v - Good.card) * h * |G'|
    have hE2_le : E2.card ≤ n * (v - Good.card) * h * Fintype.card G' := by
      let BadR := Finset.range v \ Good
      let f2 : ((ℕ × ℕ) × ℕ) × G' → ℕ × G' := fun p => (h * (v * p.1.1.1 + p.1.1.2) + p.1.2, p.2)
      have hsub : E2 ⊆ (((Finset.range n ×ˢ BadR) ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset G')).image f2 := by
        intro ⟨d', g⟩ hmem
        have h1 := Finset.mem_filter.mp hmem
        have hd'_lt : d' < n' := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
        have hj_lt : d' / (h * v) < n := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < h * v)]
          have : n' = n * (h * v) := by simp [n']; ring
          omega
        refine Finset.mem_image.mpr ⟨(((d' / (h * v), (d' / h) % v), d' % h), g),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hj_lt,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), h1.2⟩⟩,
            Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, Finset.mem_univ g⟩, ?_⟩
        ext
        · dsimp only [f2]
          have hq : d' / h = v * (d' / (h * v)) + (d' / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d' / h) v).symm
          have hd : d' = h * (d' / h) + d' % h := by
            rw [mul_comm h]; exact (Nat.div_add_mod' d' h).symm
          rw [← hq, ← hd]
        · rfl
      have hBadR_card : BadR.card = v - Good.card := by
        have hsubG : Good ⊆ Finset.range v := fun r hr => Finset.mem_range.mpr (hGood_lt r hr)
        rw [Finset.card_sdiff_of_subset hsubG, Finset.card_range]
      calc E2.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_image_le
        _ = n * (v - Good.card) * h * Fintype.card G' := by simp [Finset.card_product, hBadR_card]
    -- Bound E3.card ≤ v * Eold.card via injection E3 → Good ×ˢ Eold
    have hE3_le : E3.card ≤ v * Eold.card := by
      let mapE3 : ℕ × G' → ℕ × (ℕ × (G' × ZMod h)) := fun p =>
        let j := p.1 / (h * v)
        let r := (p.1 / h) % v
        let s : ZMod h := ((p.1 % h : ℕ) : ZMod h)
        (r, (j + (if c r false then 1 else 0), (p.2, s)))
      have hinj : Set.InjOn mapE3 (E3 : Set (ℕ × G')) := by
        intro ⟨d1, g1⟩ h1 ⟨d2, g2⟩ h2 hEq
        have hr_eq : (d1 / h) % v = (d2 / h) % v := congrArg Prod.fst hEq
        have hrest := congrArg Prod.snd hEq
        have hj_add : d1 / (h * v) + (if c ((d1 / h) % v) false then 1 else 0) =
                      d2 / (h * v) + (if c ((d2 / h) % v) false then 1 else 0) := congrArg Prod.fst hrest
        rw [hr_eq] at hj_add
        have hj_eq : d1 / (h * v) = d2 / (h * v) := Nat.add_right_cancel hj_add
        have hg_eq : g1 = g2 := congrArg (fun x => x.2.1) hrest
        have hs_z : ((d1 % h : ℕ) : ZMod h) = ((d2 % h : ℕ) : ZMod h) := congrArg (fun x => x.2.2) hrest
        have hs_eq : d1 % h = d2 % h := by
          have := congrArg ZMod.val hs_z
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt d1 (by omega)),
               ZMod.val_natCast_of_lt (Nat.mod_lt d2 (by omega))] at this
        have hd_eq : d1 = d2 := by
          have hq1 : d1 / h = v * (d1 / (h * v)) + (d1 / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d1 / h) v).symm
          have hq2 : d2 / h = v * (d2 / (h * v)) + (d2 / h) % v := by
            rw [← Nat.div_div_eq_div_mul, mul_comm v]; exact (Nat.div_add_mod' (d2 / h) v).symm
          have h1' : d1 = h * (d1 / h) + d1 % h := by rw [mul_comm h]; exact (Nat.div_add_mod' d1 h).symm
          have h2' : d2 = h * (d2 / h) + d2 % h := by rw [mul_comm h]; exact (Nat.div_add_mod' d2 h).symm
          rw [h1', h2', hq1, hq2, hj_eq, hr_eq, hs_eq]
        exact Prod.ext hd_eq hg_eq
      have hmaps : E3.image mapE3 ⊆ Good ×ˢ Eold := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨hp'.2.1, hp'.2.2⟩
      have hGood_le_v : Good.card ≤ v := by
        have : Good ⊆ Finset.range v := fun r hr => Finset.mem_range.mpr (hGood_lt r hr)
        exact (Finset.card_le_card this).trans (by rw [Finset.card_range])
      calc E3.card = (E3.image mapE3).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Good ×ˢ Eold).card := Finset.card_le_card hmaps
        _ = Good.card * Eold.card := Finset.card_product _ _
        _ ≤ v * Eold.card := Nat.mul_le_mul_right _ hGood_le_v
    -- Combine the three bounds
    have hden_pos : (0 : ℝ) < (n' : ℝ) * (Fintype.card G' : ℝ) := by positivity
    have hn'_r : (n' : ℝ) = (n : ℝ) * (v : ℝ) * (h : ℝ) := by simp [n']
    rw [div_le_iff₀ hden_pos]
    have hEnew_r : (Enew.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by exact_mod_cast hEnew_le
    have h1_r : (E1.card : ℝ) ≤ (v : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := by exact_mod_cast hE1_le
    have h2_r : (E2.card : ℝ) ≤ (n : ℝ) * ((v - Good.card : ℕ) : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := by
      exact_mod_cast hE2_le
    have h3_r : (E3.card : ℝ) ≤ (v : ℝ) * (Eold.card : ℝ) := by exact_mod_cast hE3_le
    have h2_r' : (E2.card : ℝ) ≤ η * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E2.card : ℝ) ≤ (n : ℝ) * ((v - Good.card : ℕ) : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := h2_r
        _ ≤ (n : ℝ) * (η * (v : ℝ)) * (h : ℝ) * (Fintype.card G' : ℝ) := by
            gcongr
        _ = η * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by rw [hn'_r]; ring
    have h1_r' : (E1.card : ℝ) ≤ (1 / (n : ℝ)) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E1.card : ℝ) ≤ (v : ℝ) * (h : ℝ) * (Fintype.card G' : ℝ) := h1_r
        _ = (1 / (n : ℝ)) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
            rw [hn'_r]; field_simp [show (n : ℝ) ≠ 0 by positivity]
    have h3_r' : (E3.card : ℝ) ≤
        ((Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
      calc (E3.card : ℝ) ≤ (v : ℝ) * (Eold.card : ℝ) := h3_r
        _ = ((Eold.card : ℝ) / ((n : ℝ) * (Fintype.card (G' × ZMod h) : ℝ))) * ((n' : ℝ) * (Fintype.card G' : ℝ)) := by
            rw [hn'_r, hcard_prod]
            field_simp [show (n : ℝ) ≠ 0 by positivity, show (h : ℝ) ≠ 0 by positivity,
                        show (Fintype.card G' : ℝ) ≠ 0 by positivity]
    linarith

/-- Filling exceptional distances (Section 3, eq. (6)):
Given `S' ⊆ Finset.range n'` (`n' ≥ 2`) with exceptional distance set `E' ⊆ Finset.range n'`
such that every `d < n'` with `d ∉ E'` is represented in `S' - S'`, for any `L : ℕ` and `γ > 0`,
there exists a complete restricted sparse ruler `A` of span `N > L` satisfying (6). -/
theorem patch_exceptional_distances
    (n' : ℕ) (hn' : 2 ≤ n')
    (S' E' : Finset ℕ) (hS'_lt : ∀ x ∈ S', x < n')
    (hE'_cov : ∀ d < n', d ∉ E' → ∃ x ∈ S', ∃ y ∈ S', y + d = x)
    (L : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (N : ℕ) (A : Finset ℕ),
      L < N ∧
      n' ≤ N + 1 ∧
      IsCompleteRestrictedRuler N A ∧
      ((A.card : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) +
          6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ))) := by
  classical
  obtain ⟨v, P, _Good, c, hv_gt, hP_lt, hP_card, _, _, hP_rep, _⟩ :=
    lemma3_carry_basis γ hγ (max n' L)
  have hv_gt_n' : n' < v := lt_of_le_of_lt (le_max_left _ _) hv_gt
  have hv_gt_L : L < v := lt_of_le_of_lt (le_max_right _ _) hv_gt
  let N := n' * v - 1
  have hN1 : N + 1 = n' * v := by
    have : 1 ≤ n' * v := by nlinarith
    omega
  have hN_gt_L : L < N := by
    have : 2 * v ≤ n' * v := Nat.mul_le_mul_right v hn'
    omega
  -- Coarse-fine product A0 = v * S' + P
  let A0 : Finset ℕ := (S' ×ˢ P).image (fun p => v * p.1 + p.2)
  have hA0_le : ∀ a ∈ A0, a ≤ N := by
    intro a ha
    obtain ⟨⟨x, u⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hmem
    have hx' : x < n' := hS'_lt x hx
    have hu' : u < v := hP_lt u hu
    have hlt_N : v * x + u < N + 1 := by
      rw [hN1]
      have h1 : x + 1 ≤ n' := hx'
      calc v * x + u < v * x + v := Nat.add_lt_add_left hu' _
        _ = v * (x + 1) := by ring
        _ ≤ v * n' := Nat.mul_le_mul_left v h1
        _ = n' * v := by ring
    dsimp only
    omega
  -- Bad bands: terminal band n' - 1, plus every band t < n' where t ∈ E' or t + 1 ∈ E'
  let BadBands : Finset ℕ :=
    (Finset.range n').filter (fun t => t = n' - 1 ∨ t ∈ E' ∨ t + 1 ∈ E')
  let J := BadBands.card
  have hJ_pos : 1 ≤ J := by
    have hmem : n' - 1 ∈ BadBands :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
    exact Finset.card_pos.mpr ⟨n' - 1, hmem⟩
  have hJ_le_n' : J ≤ n' := by
    calc J ≤ (Finset.range n').card := Finset.card_filter_le _ _
      _ = n' := Finset.card_range n'
  have hJ_le_2H : J ≤ 2 * E'.card + 1 := by
    have hsub : BadBands ⊆ insert (n' - 1) (E' ∪ E'.image (· - 1)) := by
      intro t ht
      have hp := (Finset.mem_filter.mp ht).2
      rcases hp with rfl | htE | ht1E
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ htE)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨t + 1, ht1E, by omega⟩))
    calc J ≤ (insert (n' - 1) (E' ∪ E'.image (· - 1))).card := Finset.card_le_card hsub
      _ ≤ (E' ∪ E'.image (· - 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ E'.card + (E'.image (· - 1)).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ E'.card + E'.card + 1 := by
          have := Finset.card_image_le (s := E') (f := (· - 1)); omega
      _ = 2 * E'.card + 1 := by omega
  -- Common block [s0] and spaced right endpoints for each bad band
  let s0 := Nat.sqrt (J * v) + 1
  have hs0_pos : 1 ≤ s0 := Nat.succ_pos _
  have hs0_sq_gt : J * v < s0 * s0 := Nat.lt_succ_sqrt (J * v)
  have hs0_le_v : s0 ≤ v := by
    have hlt : J * v < v * v := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hJ_le_n' hv_gt_n') (by omega)
    have hsq : Nat.sqrt (J * v) < v := by
      rw [Nat.sqrt_lt', sq]
      exact hlt
    omega
  have hJ_le_s0 : J ≤ s0 := by
    have : J * J < s0 * s0 := by
      have : J * J ≤ J * v := Nat.mul_le_mul_left J (le_of_lt (lt_of_le_of_lt hJ_le_n' hv_gt_n'))
      omega
    nlinarith
  let Block : Finset ℕ := Finset.range s0
  let Endpoints : Finset ℕ :=
    BadBands.biUnion fun t =>
      (Finset.range (v / s0 + 1)).image fun j => min N (t * v + (j + 1) * s0 - 1)
  let A : Finset ℕ := A0 ∪ (Block ∪ Endpoints)
  have hn'_le_N1 : n' ≤ N + 1 := by
    rw [hN1]
    exact Nat.le_mul_of_pos_right n' (by omega)
  have hv_le_N : v ≤ N := by
    have : 2 * v ≤ n' * v := Nat.mul_le_mul_right v hn'
    omega
  refine ⟨N, A, hN_gt_L, hn'_le_N1, ⟨?_, ?_⟩, ?_⟩
  · -- ∀ a ∈ A, a ≤ N
    intro a ha
    rcases Finset.mem_union.mp ha with ha0 | hbe
    · exact hA0_le a ha0
    · rcases Finset.mem_union.mp hbe with hb | he
      · have ha_lt : a < s0 := Finset.mem_range.mp hb
        omega
      · obtain ⟨t, _, hj⟩ := Finset.mem_biUnion.mp he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
        exact min_le_left _ _
  · -- Completeness: every 1 ≤ d ≤ N is represented in A - A
    intro d hd1 hdN
    let t := d / v
    let r := d % v
    have hr_lt : r < v := Nat.mod_lt d (by omega)
    have ht_lt : t < n' := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < v)]
      omega
    have hd_eq : d = t * v + r := (Nat.div_add_mod' d v).symm
    by_cases hbad : t ∈ BadBands
    · -- d lies in a bad band: covered by Endpoints - Block!
      let j := r / s0
      have hj_lt : j < v / s0 + 1 := by
        have : r / s0 ≤ v / s0 := Nat.div_le_div_right (le_of_lt hr_lt)
        omega
      let e := min N (t * v + (j + 1) * s0 - 1)
      have he_mem : e ∈ A :=
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, hbad, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt)⟩))
      have hd_le_e : d ≤ e := by
        apply le_min hdN
        have h1 : r < (j + 1) * s0 := by
          have hj_eq : j = r / s0 := rfl
          rw [hj_eq]
          have := Nat.lt_div_mul_add (a := r) (b := s0) (by omega)
          nlinarith
        omega
      have he_sub_lt : e - d < s0 := by
        have he_le : e ≤ t * v + (j + 1) * s0 - 1 := min_le_right _ _
        have hj_le : j * s0 ≤ r := Nat.div_mul_le_self r s0
        have hjs : (j + 1) * s0 = j * s0 + s0 := by ring
        omega
      refine ⟨e - d, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr he_sub_lt)), ?_⟩
      rwa [Nat.sub_add_cancel hd_le_e]
    · -- d lies in a good band: t < n' - 1, t ∉ E', t + 1 ∉ E'
      have hnot_cond : ¬ (t = n' - 1 ∨ t ∈ E' ∨ t + 1 ∈ E') := fun h =>
        hbad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, h⟩)
      push Not at hnot_cond
      obtain ⟨ht_ne, ht_nE, ht1_nE⟩ := hnot_cond
      obtain ⟨u1, hu1, u2, hu2, hu_diff⟩ := hP_rep r hr_lt false
      let c_bit := c r false
      let t_req := t + if c_bit then 1 else 0
      have ht_req_lt : t_req < n' := by
        dsimp only [t_req]; split_ifs <;> omega
      have ht_req_nE : t_req ∉ E' := by
        dsimp only [t_req]; split_ifs <;> simpa
      obtain ⟨x1, hx1, x2, hx2, hx_diff⟩ := hE'_cov t_req ht_req_lt ht_req_nE
      refine ⟨v * x2 + u2,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x2, u2), Finset.mem_product.mpr ⟨hx2, hu2⟩, rfl⟩), ?_⟩
      have hsum : v * x2 + u2 + d = v * x1 + u1 := by
        zify
        have hx_z : (x1 : ℤ) - x2 = (t : ℤ) + (if c_bit then 1 else 0) := by
          have h1 : (x2 : ℤ) + (t_req : ℤ) = (x1 : ℤ) := by exact_mod_cast hx_diff
          have htr : (t_req : ℤ) = (t : ℤ) + (if c_bit then 1 else 0) := by
            dsimp only [t_req]; split_ifs <;> simp
          linarith
        have hd_z : (d : ℤ) = (t : ℤ) * v + r := by exact_mod_cast hd_eq
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hu_diff
        rw [hd_z]
        have hdiff_z : ((v : ℤ) * x1 + u1) - ((v : ℤ) * x2 + u2) = (v : ℤ) * ((x1 : ℤ) - x2) + ((u1 : ℤ) - u2) := by ring
        rw [hx_z, hu_diff] at hdiff_z
        split_ifs at hdiff_z <;> linarith
      rw [hsum]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x1, u1), Finset.mem_product.mpr ⟨hx1, hu1⟩, rfl⟩)
  · -- Cardinality bound (6)
    have hA0_card : A0.card ≤ S'.card * P.card :=
      Finset.card_image_le.trans (by rw [Finset.card_product])
    have hEnd_card : Endpoints.card ≤ J * (v / s0 + 1) := by
      calc Endpoints.card ≤ ∑ t ∈ BadBands, ((Finset.range (v / s0 + 1)).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ BadBands, (v / s0 + 1) :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [Finset.card_range])
        _ = J * (v / s0 + 1) := by simp [J]
    have hadd_le : Block.card + Endpoints.card ≤ 3 * s0 := by
      have hmul : J * (v / s0) < s0 := by
        have h1 : (J * (v / s0)) * s0 ≤ J * v := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left J (Nat.div_mul_le_self v s0)
        nlinarith only [h1, hs0_sq_gt]
      have hB : Block.card = s0 := Finset.card_range s0
      nlinarith only [hmul, hB, hEnd_card, hJ_le_s0]
    have hA_le : A.card ≤ S'.card * P.card + 3 * s0 := by
      calc A.card ≤ A0.card + (Block ∪ Endpoints).card := Finset.card_union_le _ _
        _ ≤ A0.card + (Block.card + Endpoints.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S'.card * P.card + 3 * s0 := Nat.add_le_add hA0_card hadd_le
    -- Convert to ℝ: s0 ≤ 2 * √(J * v)
    have hs0_real : (s0 : ℝ) ≤ 2 * Real.sqrt ((J : ℝ) * (v : ℝ)) := by
      have h1 : (Nat.sqrt (J * v) : ℝ) ≤ Real.sqrt ((J : ℝ) * (v : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hsq : Nat.sqrt (J * v) * Nat.sqrt (J * v) ≤ J * v := Nat.sqrt_le (J * v)
        have : (Nat.sqrt (J * v) : ℝ) ^ 2 = ((Nat.sqrt (J * v) * Nat.sqrt (J * v) : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact_mod_cast hsq
      have h1_le : (1 : ℝ) ≤ Real.sqrt ((J : ℝ) * (v : ℝ)) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have : 1 ≤ J * v := by nlinarith
        exact_mod_cast this
      have hs0' : (s0 : ℝ) = (Nat.sqrt (J * v) : ℝ) + 1 := by simp [s0]
      linarith
    have hsqrt_N1 : Real.sqrt ((N + 1 : ℕ) : ℝ) = Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ) := by
      rw [hN1, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n')]
    have hsn_pos : 0 < Real.sqrt (n' : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hv_pos_nat : 0 < v := by omega
    have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hv_pos_nat)
    rw [hsqrt_N1, div_le_iff₀ (mul_pos hsn_pos hsv_pos)]
    have hpart1 : (S'.card : ℝ) * (P.card : ℝ) ≤
        (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
      calc (S'.card : ℝ) * (P.card : ℝ)
          ≤ (S'.card : ℝ) * ((1 + γ) * Real.sqrt (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hP_card (Nat.cast_nonneg _)
        _ = (1 + γ) * ((S'.card : ℝ) / Real.sqrt (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
            field_simp [hsn_pos.ne']
    have hpart2 : (3 * s0 : ℝ) ≤
        6 * Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ)) * (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) := by
      have hJ_r : (J : ℝ) ≤ 2 * (E'.card : ℝ) + 1 := by exact_mod_cast hJ_le_2H
      have hprod_sqrt : Real.sqrt (2 * ((E'.card : ℝ) / (n' : ℝ)) + 1 / (n' : ℝ)) *
          (Real.sqrt (n' : ℝ) * Real.sqrt (v : ℝ)) = Real.sqrt ((2 * (E'.card : ℝ) + 1) * (v : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [show (n' : ℝ) ≠ 0 by positivity]
      rw [mul_assoc, hprod_sqrt]
      have hsqrt_le : Real.sqrt ((J : ℝ) * (v : ℝ)) ≤ Real.sqrt ((2 * (E'.card : ℝ) + 1) * (v : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJ_r (Nat.cast_nonneg v))
      linarith
    have hA_r : (A.card : ℝ) ≤ (S'.card : ℝ) * (P.card : ℝ) + 3 * (s0 : ℝ) := by exact_mod_cast hA_le
    linarith

end AutocorrRulers.Patching
