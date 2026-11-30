import AutocorrRulers.Tower
import AutocorrRulers.CertVerify

/-!
# Main Theorems: Erdős Problem #170 (`16 |A|² ≤ 39 N` and `c² ≤ 2.4374156320573504`)

Combines:
1. `Tower.erdos_170_autocorrelation_bound` — the **General Autocorrelation Reduction Theorem**
   via the Ruzsa-split infinitesimal tower: for every `ν ≥ 2` and every nonnegative discrete height
   profile `b : HeightProfile ν` satisfying `CPlus b b i e ≥ 1` for all `i < ν, e ∈ {0, 1}`,
   arbitrarily large complete restricted sparse rulers achieve `|A|² / N ≤ |b|² + ε`.
2. `CertVerify.certProfile` — our kernel-verified `ν = 2000`, `Q = 10^8` asymmetric single-atom
   certificate (`8` parallel `decide` slices, `0 native_decide`), proving
   `certProfile.mass ^ 2 = 24374156320573504 / 10000000000000000 < 39 / 16 = 2.4375`.

Headline corollaries:
- `erdos_170_exact_bound`: for every `ε > 0` and `L : ℕ`, `∃ N > L, ∃ A`, complete restricted
  sparse ruler with `|A|² / N ≤ 24374156320573504 / 10000000000000000 + ε`.
- `erdos_170_39_16`: for every `L : ℕ`, `∃ N > L, ∃ A`, complete restricted sparse ruler with
  `16 * A.card ^ 2 ≤ 39 * N` (i.e. `|A|² / N ≤ 39 / 16 = 2.4375`).
-/

noncomputable section

open AutocorrRulers.CarryFolding AutocorrRulers.Profile AutocorrRulers.Profile.HeightProfile
open AutocorrRulers.Tower AutocorrRulers.CertVerify

namespace AutocorrRulers

/-- **Theorem 1 (General Autocorrelation Reduction for Erdős Problem #170):**
For every `ν ≥ 2`, every nonnegative height profile `b : HeightProfile ν` with
`CPlus b b i e ≥ 1` for all `i < ν, e ∈ {0, 1}`, every `ε > 0`, and every `L : ℕ`,
there exist `N > L` and a complete restricted sparse ruler `A ⊆ {0, …, N}` with
`|A|² / N ≤ |b|² + ε`. -/
theorem erdos_170_autocorrelation_bound
    {ν : ℕ} (hν : 2 ≤ ν) (b : HeightProfile ν)
    (hb : ∀ i : Fin ν, ∀ e : Fin 2, 1 ≤ CPlus b b i e)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧
      ((A.card : ℝ) ^ 2 / (N : ℝ) ≤ b.mass ^ 2 + ε) :=
  Tower.erdos_170_autocorrelation_bound hν b hb ε hε L

/-- **Theorem 2 (Exact Record Bound `c² ≤ 2.4374156320573504`):**
For every `ε > 0` and every `L : ℕ`, there exist `N > L` and a complete restricted sparse ruler
`A ⊆ {0, …, N}` with `|A|² / N ≤ 24374156320573504 / 10000000000000000 + ε`. -/
theorem erdos_170_exact_bound (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧
      ((A.card : ℝ) ^ 2 / (N : ℝ) ≤ (24374156320573504 : ℝ) / 10000000000000000 + ε) := by
  obtain ⟨N, hN, A, hRuler, hbound⟩ :=
    Tower.erdos_170_autocorrelation_bound (by norm_num : 2 ≤ 2000) certProfile
      certProfile_cplus_ge_one ε hε L
  rw [certProfile_mass_sq] at hbound
  exact ⟨N, hN, A, hRuler, hbound⟩

/-- **Theorem 3 (Clean Rational World Record `16 |A|² ≤ 39 N`, i.e., `c² ≤ 39 / 16 = 2.4375`):**
For every `L : ℕ`, there exist `N > L` and a complete restricted sparse ruler `A ⊆ {0, …, N}`
satisfying `16 * A.card ^ 2 ≤ 39 * N`. -/
theorem erdos_170_39_16 (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ,
      IsCompleteRestrictedRuler N A ∧ 16 * A.card ^ 2 ≤ 39 * N := by
  let ε : ℝ := 39 / 16 - (24374156320573504 : ℝ) / 10000000000000000
  have hε : 0 < ε := by dsimp [ε]; norm_num
  obtain ⟨N, hN, A, hRuler, hbound⟩ := erdos_170_exact_bound ε hε L
  have hle_39_16 : (A.card : ℝ) ^ 2 / (N : ℝ) ≤ 39 / 16 := by
    have heq : (24374156320573504 : ℝ) / 10000000000000000 + ε = 39 / 16 := by dsimp [ε]; ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (16 : ℝ) * (A.card : ℝ) ^ 2 ≤ (39 : ℝ) * (N : ℝ) := by
    have h1 := (div_le_iff₀ hN_pos).mp hle_39_16
    linarith
  have hnat : 16 * A.card ^ 2 ≤ 39 * N := by exact_mod_cast hreal
  exact ⟨N, hN, A, hRuler, hnat⟩

end AutocorrRulers
