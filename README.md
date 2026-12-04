# Erdős Problem #170: Continuous Autocorrelation Reduction and `16 |A|² ≤ 39 N` (Lean 4)

[![Lean 4 Verification](https://github.com/lluiseriksson/erdos-170-autocorrelation/actions/workflows/lean.yml/badge.svg)](https://github.com/lluiseriksson/erdos-170-autocorrelation/actions/workflows/lean.yml)

**Paper (AIRR.SCIENCE):** [`ARR-2026-10K61V251K9NX9NG`](https://airr.science/papers/ARR-2026-10K61V251K9NX9NG/) · **PDF:** [`paper/main.pdf`](paper/main.pdf)

Complete, kernel-verified **Lean 4.31.0 / Mathlib** formalization proving the **Continuous Autocorrelation Reduction Theorem** for restricted sparse rulers (**Erdős Problem #170**) via an **infinitesimal Ruzsa-split tower**—yielding the exact variational characterization $c^2 = \mathcal{A}$ (Corollary 1.3 of the paper)—together with an exact kernel-verified `ν = 2000`, `Q = 10^8` asymmetric single-atom certificate establishing:

$$c^2 \;=\; \mathcal{A} \;=\; \lim_{N \to \infty} \frac{M(N)^2}{N} \;\le\; \frac{24{,}374{,}156{,}320{,}573{,}504}{10{,}000{,}000{,}000{,}000{,}000} \;=\; 2.4374156320573504 \;<\; \frac{39}{16} \;=\; 2.4375.$$

This closes **99.5%** of the gap between Wichmann's 1963 upper bound (`3.000`) and Leech's 1956 lower bound (`2.434467256...`), sitting within `0.00295` of Leech's lower bound.

> **Open status & calibration note:** While Corollary 1.3 proves the exact identity $c^2 = \mathcal{A}$, the exact numerical value of $c^2 = \mathcal{A}$ remains open. Our bound $c^2 \le 2.4374156320573504 < 39/16$ is verified **end-to-end in Lean 4.31.0 + Mathlib** (zero `sorry`, zero `native_decide`). A tighter numerical upper bound $c < 1.5610178217$ ($c^2 < 2.436777$) together with a lower bound $c > 1.5602939647$ ($c^2 > 2.434517$), certified in SageMath (with Lean 4.24.0 checking the forward transfer and effective series), is published in [`ARR-2026-3Y19VD63TP8SHBP5`](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/).

## Historical Progression of Upper Bounds on $c^2$

| Year / Date | Work | Upper Bound on $c^2$ | Formal Verification |
| :--- | :--- | :--- | :--- |
| 1956 | Leech (lower bound) | $c^2 \ge 2.434467256\dots$ | Classical |
| 1963 | Wichmann | $c^2 \le 3.000$ | Classical |
| 2026-11-29 | Anonymous (`[An26]`, `ARR-2026-0M01J8552W9GAR5R`) | $c^2 \le 2.9912 < 3$ | None public |
| 2026-11-29 | Eriksson (`[Er26]`, `ARR-2026-2HF5FA61MH8CQVM7`) | $c^2 \le 73/25 = 2.920$ | Lean 4.31.0 |
| 2026-11-30 | `schulzee` (iterated $\mathbb{Z}/2$ parity tower) | $c^2 \le 2.648747012$ | None public |
| **2026-11-30** | **This work (Ruzsa-split infinitesimal tower, `ARR-2026-10K61V251K9NX9NG`)** | **$c^2 \le 2.4374156320573504 < 39/16$** | **End-to-end Lean 4.31.0 + Mathlib (0 `sorry`, 0 `native_decide`)** |
| 2026-12-03 | Anonymous (`ARR-2026-3Y19VD63TP8SHBP5`) | $c^2 < 2.436777$ ($c < 1.5610178217$) | SageMath certificate + Lean 4.24.0 transfer/series |

## Formalized Headline Theorems

All three headline theorems in [`AutocorrRulers/Main.lean`](AutocorrRulers/Main.lean) depend **exclusively** on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **`AutocorrRulers.erdos_170_autocorrelation_bound`** (General Autocorrelation Reduction):
   ```lean
   theorem erdos_170_autocorrelation_bound
       {ν : ℕ} (hν : 2 ≤ ν) (b : HeightProfile ν)
       (hb : ∀ i : Fin ν, ∀ e : Fin 2, 1 ≤ CPlus b b i e)
       (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
       ∃ N > L, ∃ A : Finset ℕ,
         IsCompleteRestrictedRuler N A ∧
         ((A.card : ℝ) ^ 2 / (N : ℝ) ≤ b.mass ^ 2 + ε)
   ```
2. **`AutocorrRulers.erdos_170_exact_bound`** (Exact Certificate Bound):
   ```lean
   theorem erdos_170_exact_bound (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
       ∃ N > L, ∃ A : Finset ℕ,
         IsCompleteRestrictedRuler N A ∧
         ((A.card : ℝ) ^ 2 / (N : ℝ) ≤ (24374156320573504 : ℝ) / 10000000000000000 + ε)
   ```
3. **`AutocorrRulers.erdos_170_39_16`** (Clean Rational Bound `16 |A|² ≤ 39 N`):
   ```lean
   theorem erdos_170_39_16 (L : ℕ) :
       ∃ N > L, ∃ A : Finset ℕ,
         IsCompleteRestrictedRuler N A ∧ 16 * A.card ^ 2 ≤ 39 * N
   ```

## Repository Architecture

- `AutocorrRulers/RuzsaSplit.lean` — Primitive-root Ruzsa difference-set partition $R_1 = A \sqcup B$ inside $H = \mathbb{Z}/(p_0 - 1) \times \mathbb{F}_{p_0}$, partitioning non-axis elements disjointly into $R_{AA}, R_{BA}, R_{AB}, R_{BB}$.
- `AutocorrRulers/Profile.lean` — Discrete height profiles `HeightProfile ν` with endpoint atoms, deterministic domination `Dominates`, directional pair scores `CPlus`/`CMinus`, and the universal double-fibre parabola seed `double_fibre_seed` valid for every $\nu \ge 2$.
- `AutocorrRulers/FiniteHypergeom.lean` — Exact finite-sum hypergeometric mean, negative-covariance variance bound $\mathrm{Var} \le \mu$, product-space independence, and Chebyshev concentration `prod_sum_chebyshev` (no MeasureTheory).
- `AutocorrRulers/HyperplaneCover.lean` — Simultaneous hyperplane covers over $\mathbb{F}_q$ via Galois-field subspace constructions.
- `AutocorrRulers/SplitStep.lean` — Single Ruzsa-split inductive step `ruzsa_split_step` with exact forward/backward matching recovery and zero $r_S(2D)$ / $J_D$ collisions.
- `AutocorrRulers/CarryFolding.lean`, `FoldingAndPatching.lean`, `Patching.lean` — Ruzsa cyclic difference bases, carry-synchronized cyclic folding, and Erdős–Gál exceptional-band patching.
- `AutocorrRulers/Tower.lean` — Inductive `IsFoldable` coordinate folding, one-step bootstrap, $K$-step steady-state tower, and `erdos_170_autocorrelation_bound`.
- `AutocorrRulers/CertData.lean`, `Check/Slice0.lean`..`Slice7.lean`, `CheckAll.lean`, `CertVerify.lean` — Exact $\nu = 2000, Q = 10^8$ asymmetric single-atom profile (`L_INT = 62665032`, `1680` nonzero bins summing to `93457216`, `b_R = 0`), kernel-verified across 8 parallel `decide` slices (`0 native_decide`).
- `AutocorrRulers/Main.lean` & `CheckAxioms.lean` — Main theorems and axiom audit.
- `data/cert_autocorr_nu2000.json` & `scripts/verify_cert_exact.py` — Independent arbitrary-precision Python verification of all 4,000 exact integer inequalities.
- `paper/main.tex` & `paper/main.pdf` — Self-contained 21-page research manuscript (including complete proofs of all lemmas, exact variational proof of $c^2 = \mathcal{A}$, and Appendix A listing all 1,360 nontrivial integer weights).

## Reproducing Locally

```bash
lake exe cache get
lake build AutocorrRulers
lake env lean CheckAxioms.lean
python3 scripts/verify_cert_exact.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
