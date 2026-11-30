import AutocorrRulers.Profile
import AutocorrRulers.CertData
import AutocorrRulers.CheckAll
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Bridge from Kernel-Verified Integer Slices to `HeightProfile 2000`

Connects the 8 kernel-verified `decide` theorems (`Check/Slice0..7.lean`) and `CertData.tail_ok`
to a formal `HeightProfile 2000` (`certProfile`) proving:
1. `∀ i : Fin 2000, ∀ e : Fin 2, 1 ≤ CPlus certProfile certProfile i e`.
2. `certProfile.mass = 156122248 / 100000000`.
3. `certProfile.mass ^ 2 = 24374156320573504 / 10000000000000000 < 39 / 16`.
-/

noncomputable section

open scoped BigOperators
open AutocorrRulers.Profile AutocorrRulers.CertData AutocorrRulers.Check

namespace AutocorrRulers.CertVerify

/-- The concrete `2000`-bin rational height profile from `CertData`. -/
def certProfile : HeightProfile 2000 where
  bins a := ((B_all.getD a.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ)
  atomL := (L_INT : ℝ) / (Q_DEN : ℝ)
  atomR := 0
  hbins _ := by positivity
  hatomL := by positivity
  hatomR := le_rfl

private lemma dotSimple_eq_sum :
    ∀ (xs ys : List Nat) (acc : Nat),
      dotSimple xs ys acc = acc + ∑ t ∈ Finset.range (min xs.length ys.length), xs.getD t 0 * ys.getD t 0
  | [], _, acc => by simp [dotSimple]
  | _ :: _, [], acc => by simp [dotSimple]
  | x :: xs, y :: ys, acc => by
    simp only [dotSimple, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ']
    rw [dotSimple_eq_sum xs ys (Nat.add acc (Nat.mul x y))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Nat.mul_eq]
    omega

private lemma B_all_getD_lt_Z0 {a : ℕ} (ha : a < Z0) : B_all.getD a 0 = 0 := by
  unfold B_all
  simp [List.getD, List.getElem?_append_left, ha]

private lemma B_all_getD_ge_Z0 {a : ℕ} (ha : Z0 ≤ a) : B_all.getD a 0 = B_nz.getD (a - Z0) 0 := by
  unfold B_all
  have hlen : (List.replicate Z0 0).length = Z0 := List.length_replicate
  simp [List.getD, List.getElem?_append_right, hlen, ha]

private lemma corrAt_eq_fin_sum (k : ℕ) :
    corrAt k = ∑ a : Fin 2000, B_all.getD a.1 0 * B_all.getD (a.1 + k) 0 := by
  unfold corrAt
  rw [dotSimple_eq_sum, Nat.zero_add]
  have hlen_nz : B_nz.length = 1680 := B_nz_length
  have hlen_drop : (B_nz.drop k).length = 1680 - k := by rw [List.length_drop, hlen_nz]
  have hmin : min B_nz.length (B_nz.drop k).length = 1680 - k := by omega
  rw [hmin]
  -- Rewrite Fin 2000 sum as range 2000 sum and split off a < 320 and a + k ≥ 2000
  rw [Fin.sum_univ_eq_sum_range (fun a => B_all.getD a 0 * B_all.getD (a + k) 0)]
  have hdrop_getD : ∀ t, (B_nz.drop k).getD t 0 = B_nz.getD (t + k) 0 := by
    intro t
    simp [List.getD, List.getElem?_drop, Nat.add_comm]
  simp_rw [hdrop_getD]
  -- Reindex t ∈ range (1680 - k) ↦ a = t + 320 ∈ Ico 320 (2000 - k)
  have hsum_zero_lo : ∀ a < 320, B_all.getD a 0 * B_all.getD (a + k) 0 = 0 := by
    intro a ha
    rw [B_all_getD_lt_Z0 ha, zero_mul]
  have hsum_zero_hi : ∀ a, 2000 - k ≤ a → B_all.getD a 0 * B_all.getD (a + k) 0 = 0 := by
    intro a ha
    have hge : B_all.length ≤ a + k := by rw [B_all_length]; omega
    have h0 : B_all.getD (a + k) 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none hge]
    rw [h0, mul_zero]
  have hrange_eq : ∑ a ∈ Finset.range 2000, B_all.getD a 0 * B_all.getD (a + k) 0 =
      ∑ a ∈ Finset.Ico 320 (2000 - k), B_all.getD a 0 * B_all.getD (a + k) 0 := by
    symm
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · intro a ha hnot
      simp only [Finset.mem_range, Finset.mem_Ico, not_and, not_lt] at ha hnot
      by_cases hlt : a < 320
      · exact hsum_zero_lo a hlt
      · exact hsum_zero_hi a (hnot (by omega))
  rw [hrange_eq]
  apply Finset.sum_bij (fun t _ => t + 320)
  · intro t ht; simp only [Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
  · intro t1 _ t2 _ h; omega
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    exact ⟨a - 320, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t ht
    have h1 : B_all.getD (t + 320) 0 = B_nz.getD t 0 := by
      rw [B_all_getD_ge_Z0 (show Z0 ≤ t + 320 by show 320 ≤ t + 320; omega)]
      simp [Z0]
    have h2 : B_all.getD (t + 320 + k) 0 = B_nz.getD (t + k) 0 := by
      rw [B_all_getD_ge_Z0 (show Z0 ≤ t + 320 + k by show 320 ≤ t + 320 + k; omega)]
      have : t + 320 + k - 320 = t + k := by omega
      simp [Z0, this]
    rw [h1, h2]

private lemma checkBin_sound {bi c0 c1 : Nat} (h : checkBin bi c0 c1 = true) :
    TARGET_SQ ≤ NU * (c0 + L_INT * bi) ∧ TARGET_SQ ≤ NU * (c1 + L_INT * bi) := by
  unfold checkBin at h
  dsimp only at h
  cases h0 : Nat.ble TARGET_SQ (NU * (c0 + L_INT * bi)) <;>
  cases h1 : Nat.ble TARGET_SQ (NU * (c1 + L_INT * bi))
  · simp [h0, h1] at h
  · simp [h0, h1] at h
  · simp [h0, h1] at h
  · exact ⟨Nat.le_of_ble_eq_true h0, Nat.le_of_ble_eq_true h1⟩

private lemma checkWalk_sound :
    ∀ (cnt lo : ℕ),
      checkWalk (B_all.drop lo) (B_nz.drop lo) (dotSimple B_nz (B_nz.drop lo) 0) cnt = true →
      ∀ i, lo ≤ i → i < lo + cnt →
        TARGET_SQ ≤ NU * (corrAt i + L_INT * B_all.getD i 0) ∧
        TARGET_SQ ≤ NU * (corrAt (i + 1) + L_INT * B_all.getD i 0)
  | 0, _, _, _, hlo, hhi => by omega
  | Nat.succ n, lo, hw, i, hlo, hhi => by
    cases hdrop : B_all.drop lo with
    | nil => simp [hdrop, checkWalk] at hw
    | cons bi bs =>
      have hbi : bi = B_all.getD lo 0 := by
        have := congrArg List.head? hdrop
        simp [List.head?_drop] at this
        have hlt : lo < B_all.length := by
          by_contra hge
          have : B_all.drop lo = [] := List.drop_eq_nil_of_le (by omega)
          rw [this] at hdrop; cases hdrop
        simp [List.getD, List.getElem?_eq_getElem hlt] at this ⊢
        exact this.symm
      have hbs : bs = B_all.drop (lo + 1) := by
        have := congrArg List.tail hdrop
        simpa [List.tail_drop] using this.symm
      have htail : (B_nz.drop lo).tail = B_nz.drop (lo + 1) := List.tail_drop
      rw [hdrop] at hw
      unfold checkWalk at hw
      dsimp only at hw
      rw [htail] at hw
      cases hcb : checkBin bi (dotSimple B_nz (B_nz.drop lo) 0) (dotSimple B_nz (B_nz.drop (lo + 1)) 0) with
      | false => simp [hcb] at hw
      | true =>
        simp only [hcb] at hw
        by_cases hi : i = lo
        · subst hi
          rw [hbi] at hcb
          exact checkBin_sound hcb
        · rw [hbs] at hw
          exact checkWalk_sound n (lo + 1) hw i (by omega) (by omega)

private lemma checkSlice_sound {lo hi : ℕ} (h : checkSlice lo hi = true) :
    ∀ i, lo ≤ i → i < hi →
      TARGET_SQ ≤ NU * (corrAt i + L_INT * B_all.getD i 0) ∧
      TARGET_SQ ≤ NU * (corrAt (i + 1) + L_INT * B_all.getD i 0) := by
  intro i hlo hhi
  exact checkWalk_sound (hi - lo) lo h i hlo (by omega)

private lemma checkTail_sound :
    ∀ (k : ℕ) (xs : List Nat), checkTail xs = true → k < xs.length →
      TARGET_SQ ≤ NU * (L_INT * xs.getD k 0)
  | _, [], _, hk => by simp at hk
  | 0, bi :: bs, hw, _ => by
    unfold checkTail at hw
    cases h0 : Nat.ble TARGET_SQ (NU * (L_INT * bi))
    · simp [h0] at hw
    · simpa [List.getD] using Nat.le_of_ble_eq_true h0
  | Nat.succ k, bi :: bs, hw, hk => by
    unfold checkTail at hw
    cases h0 : Nat.ble TARGET_SQ (NU * (L_INT * bi))
    · simp [h0] at hw
    · simp [h0] at hw
      simpa [List.getD] using checkTail_sound k bs hw (by simpa using hk)

private lemma all_bins_nat_ok (i : Fin 2000) :
    TARGET_SQ ≤ NU * (corrAt i.1 + L_INT * B_all.getD i.1 0) ∧
    TARGET_SQ ≤ NU * (corrAt (i.1 + 1) + L_INT * B_all.getD i.1 0) := by
  by_cases h0 : i.1 < 109
  · exact checkSlice_sound slice_0_ok i.1 (by omega) h0
  · by_cases h1 : i.1 < 226
    · exact checkSlice_sound slice_1_ok i.1 (by omega) h1
    · by_cases h2 : i.1 < 352
      · exact checkSlice_sound slice_2_ok i.1 (by omega) h2
      · by_cases h3 : i.1 < 493
        · exact checkSlice_sound slice_3_ok i.1 (by omega) h3
        · by_cases h4 : i.1 < 652
          · exact checkSlice_sound slice_4_ok i.1 (by omega) h4
          · by_cases h5 : i.1 < 841
            · exact checkSlice_sound slice_5_ok i.1 (by omega) h5
            · by_cases h6 : i.1 < 1087
              · exact checkSlice_sound slice_6_ok i.1 (by omega) h6
              · by_cases h7 : i.1 < 1680
                · exact checkSlice_sound slice_7_ok i.1 (by omega) h7
                · -- Tail i ∈ [1680, 2000)
                  have htail := checkTail_sound (i.1 - 1680) (B_all.drop 1680) tail_ok (by
                    rw [List.length_drop, B_all_length]; omega)
                  have hget : (B_all.drop 1680).getD (i.1 - 1680) 0 = B_all.getD i.1 0 := by
                    simp [List.getD, List.getElem?_drop, show 1680 + (i.1 - 1680) = i.1 by omega]
                  rw [hget] at htail
                  constructor <;> exact htail.trans (Nat.mul_le_mul_left NU (Nat.le_add_left _ _))

/-- Main certificate theorem: `C_+(certProfile, certProfile)(i, e) ≥ 1` for all `i < 2000`, `e ∈ {0, 1}`. -/
theorem certProfile_cplus_ge_one (i : Fin 2000) (e : Fin 2) :
    1 ≤ certProfile.CPlus certProfile i e := by
  have hnat : TARGET_SQ ≤ NU * (corrAt (i.1 + e.1) + L_INT * B_all.getD i.1 0) := by
    have hall := all_bins_nat_ok i
    fin_cases e
    · exact hall.1
    · exact hall.2
  rw [corrAt_eq_fin_sum] at hnat
  have hreal : (TARGET_SQ : ℝ) ≤
      (NU : ℝ) * ((∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) * ((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ)) +
        (L_INT : ℝ) * ((B_all.getD i.1 0 : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  unfold HeightProfile.CPlus certProfile
  have hQ_pos : (0 : ℝ) < (Q_DEN : ℝ) := by norm_num [Q_DEN]
  have hQ2_eq : (TARGET_SQ : ℝ) = (Q_DEN : ℝ) ^ 2 := by norm_num [TARGET_SQ, Q_DEN]
  have hbinAt_eq : ∀ a : Fin 2000,
      certProfile.binAt (a.1 + i.1 + e.1) = ((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ) / (Q_DEN : ℝ) := by
    intro a
    unfold HeightProfile.binAt certProfile
    have hidx : a.1 + i.1 + e.1 = a.1 + (i.1 + e.1) := by omega
    rw [hidx]
    split_ifs with hlt
    · rfl
    · have hge : B_all.length ≤ a.1 + (i.1 + e.1) := by rw [B_all_length]; omega
      simp [List.getD, List.getElem?_eq_none hge]
  change 1 ≤ (2000 : ℝ) * ((∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ) *
      certProfile.binAt (a.1 + i.1 + e.1)) +
      (L_INT : ℝ) / (Q_DEN : ℝ) * (((B_all.getD i.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ)) + 0 * _)
  simp_rw [hbinAt_eq, zero_mul, add_zero]
  have hsum_div : ∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ) *
      (((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ) / (Q_DEN : ℝ)) =
      (∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) * ((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ)) /
        (Q_DEN : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hsum_div]
  have hNU : (NU : ℝ) = 2000 := by norm_num [NU]
  rw [hNU, hQ2_eq] at hreal
  have hcomb : (2000 : ℝ) * ((∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) *
      ((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ)) / (Q_DEN : ℝ) ^ 2 +
      (L_INT : ℝ) / (Q_DEN : ℝ) * (((B_all.getD i.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ))) =
      ((2000 : ℝ) * ((∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) *
      ((B_all.getD (a.1 + (i.1 + e.1)) 0 : ℕ) : ℝ)) +
      (L_INT : ℝ) * ((B_all.getD i.1 0 : ℕ) : ℝ))) / (Q_DEN : ℝ) ^ 2 := by ring
  rw [hcomb, one_le_div (by positivity)]
  exact hreal

private lemma sumNat_eq_sum : ∀ (xs : List Nat) (acc : Nat),
    sumNat xs acc = acc + ∑ t ∈ Finset.range xs.length, xs.getD t 0
  | [], acc => by simp [sumNat]
  | x :: xs, acc => by
    simp only [sumNat, List.length_cons, Finset.sum_range_succ']
    rw [sumNat_eq_sum xs (Nat.add acc x)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq]
    omega

/-- Exact rational mass of `certProfile`: `156122248 / 100000000`. -/
theorem certProfile_mass : certProfile.mass = (156122248 : ℝ) / 100000000 := by
  have hsum_nz : ∑ t ∈ Finset.range 1680, B_nz.getD t 0 = 93457216 := by
    have h := sum_B_nz
    rw [sumNat_eq_sum, Nat.zero_add, B_nz_length] at h
    exact h
  have hsum_all : ∑ a : Fin 2000, B_all.getD a.1 0 = 93457216 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => B_all.getD a 0)]
    have h1 : ∑ a ∈ Finset.range 2000, B_all.getD a 0 = ∑ a ∈ Finset.Ico 320 2000, B_all.getD a 0 := by
      symm
      apply Finset.sum_subset
      · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · intro a ha hnot
        simp only [Finset.mem_range, Finset.mem_Ico, not_and, not_lt] at ha hnot
        exact B_all_getD_lt_Z0 (show a < Z0 by show a < 320; omega)
    rw [h1, ← hsum_nz]
    symm
    apply Finset.sum_bij (fun t _ => t + 320)
    · intro t ht; simp only [Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
    · intro t1 _ t2 _ h; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha; exact ⟨a - 320, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      rw [B_all_getD_ge_Z0 (show Z0 ≤ t + 320 by show 320 ≤ t + 320; omega)]
      simp [Z0]
  unfold HeightProfile.mass
  change (∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) / (Q_DEN : ℝ)) + (L_INT : ℝ) / (Q_DEN : ℝ) + 0 = _
  rw [add_zero, ← Finset.sum_div]
  have hcast : ∑ a : Fin 2000, ((B_all.getD a.1 0 : ℕ) : ℝ) = (93457216 : ℝ) := by
    exact_mod_cast hsum_all
  rw [hcast]
  norm_num [L_INT, Q_DEN]

/-- Exact rational upper bound `certProfile.mass ^ 2 = 24374156320573504 / 10000000000000000 < 39 / 16`. -/
theorem certProfile_mass_sq :
    certProfile.mass ^ 2 = (24374156320573504 : ℝ) / 10000000000000000 := by
  rw [certProfile_mass]; norm_num

theorem certProfile_mass_sq_lt_39_16 : certProfile.mass ^ 2 < 39 / 16 := by
  rw [certProfile_mass_sq]; norm_num

end AutocorrRulers.CertVerify
