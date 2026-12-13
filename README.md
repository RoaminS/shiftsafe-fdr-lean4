# ShiftSafe-eBH and ShiftSafe-e-GAI: Finite-Sample Prevalence-Shift Robust Batch and Online FDR Control (Lean 4)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **10 comparator-checked theorems** establishing exact finite-sample False Discovery Rate (FDR) and marginal FDR (mFDR) control under unknown prevalence shift and arbitrary dependence, for both batch multi-site screening (**ShiftSafe-eBH**) and online adaptive testing at arbitrary stopping times (**ShiftSafe-e-GAI**).

## Main Formalized Results (10 Comparator Declarations)

1. **Pointwise FDP Envelope (`ShiftSafeFDR.pointwise_fdp_bound`)**:
   For any heterogeneous shift ceilings $\rho_j > 0$, weights $w_j \ge 0$, e-values $E_j \ge 0$, and any shift-safe self-consistent decision vector $R$, proves the exact deterministic envelope $\mathrm{fdp}(H, R) \le (\alpha/m)\sum_j w_j H_j E_j / \rho_j$.
2. **Exact Finite-Sample Multi-Site ShiftSafe-eBH FDR Control (`ShiftSafeFDR.shiftsafe_ebh_fdr_control`)**:
   Under arbitrary joint dependence on any finite probability space, proves $\mathbb{E}[\mathrm{fdp}(H, R)] \le \alpha$ whenever each null e-value satisfies $\mathbb{E}[H_j E_j] \le \rho_j$ and $\sum_j w_j \le m$.
3. **Existence & Maximal Optimality (`ShiftSafeFDR.ebh_existence_and_optimality`)**:
   Constructs the maximal shift-safe self-consistent rule `ShiftSafe-eBH` and proves that it dominates every other shift-safe self-consistent rule in discovery count.
4. **Sharpness of Uncompensated e-BH Inflation (`ShiftSafeFDR.prevalence_shift_inflation_sharpness`)**:
   For every dimension $m \ge 1$, target level $\alpha > 0$, and upward prevalence shift $\rho > 1$ with $\alpha \rho \le 1$, constructs an explicit finite probability space on which naive e-BH suffers exact inflation $\mathrm{FDR} = \alpha \rho > \alpha$, whereas `ShiftSafe-eBH` restores $\mathrm{FDR} \le \alpha$.
5. **Exact Finite-Sample Adaptive Unknown-Shift Estimation (`ShiftSafeFDR.adaptive_shift_estimator_finite_fdr`)**:
   Closes the asymptotic-only gap for estimated prevalence shifts: for any high-probability upper confidence bound $\hat{U}(\omega) > 0$ with miscoverage $\mathbb{P}(\hat{U} < \rho_{\mathrm{true}}) \le \delta \le \alpha$ — with **zero independence assumption** between $\hat{U}$ and $(H, E)$ — running `ShiftSafe-eBH` at level $\alpha - \delta$ with plugin $\hat{U}(\omega)$ certifies exact finite-sample unconditional $\mathrm{FDR} \le \alpha$.
6. **Strict Dominance of Heterogeneous Multi-Site Compensation (`ShiftSafeFDR.heterogeneous_dominates_uniform`)**:
   Proves that heterogeneous per-site shift bounds $\rho_j \le \rho_{\max}$ always yield at least as many discoveries as uniform worst-case scaling by $\rho_{\max}$, and constructs an explicit strict separation for every $m \ge 2$ where uniform scaling makes $0$ discoveries while heterogeneous `ShiftSafe-eBH` makes $\ge 1$.
7. **Online Anytime ShiftSafe-e-GAI FDR Control (`ShiftSafeFDR.online_shiftsafe_egai_fdr`)**:
   For any time-varying shift sequence $\rho_t(\omega) > 0$, adaptive spending $\phi_t(\omega) \ge 0$, and arbitrary stopping time $\tau(\omega)$, certifies $\mathbb{E}[\mathrm{stopFdp}(H, R, \tau)] \le \alpha$ under the stopped wealth invariant $\sum_{t < \tau} \phi_t / (R_{<t} + 1) \le \alpha$.
8. **Online Anytime ShiftSafe-e-GAI mFDR Control (`ShiftSafeFDR.online_shiftsafe_egai_mfdr`)**:
   Under the discovery-regenerating budget $\sum_{t < \tau} \phi_t \le \alpha \max(1, R_{<\tau})$, certifies exact anytime $\mathbb{E}[V(\tau)] \le \alpha\,\mathbb{E}[\max(1, R(\tau))]$.
9. **Zero $\alpha$-Death & Exact Wealth Regeneration (`ShiftSafeFDR.online_zero_alpha_death`)**:
   For any fractional investing schedule $\gamma_t \in [0, 1)$, proves strict eternal positivity $W_t > 0$ for both FDR and mFDR wealth processes, exact telescoping $\sum_{t < N} \gamma_t W_t^{\mathrm{FDR}} = \alpha - W_N^{\mathrm{FDR}}$, full $+\alpha$ wealth regeneration after every subsequent discovery, and the exact budget invariant $\sum_{t < N} \gamma_t W_t^{\mathrm{mFDR}} \le \alpha \max(1, R_{<N})$.
10. **End-to-End Branching-Tree Filtration Soundness (`ShiftSafeFDR.tree_filtration_tower_validity`)**:
    Formalizes an explicit finite adaptive branching-tree filtration `OnlineTree K` and proves by structural induction — without any external martingale axiom — that both `TreeFdrValid` implies `treeFdp T 0 0 <= alpha` and `TreeMfdrValid` implies `treeMfdrExcess alpha T 0 0 <= 0`.

## Scope and Honesty Notes

- **10 comparator declarations** (`comparator.json`): `pointwise_fdp_bound`, `shiftsafe_ebh_fdr_control`, `ebh_existence_and_optimality`, `prevalence_shift_inflation_sharpness`, `adaptive_shift_estimator_finite_fdr`, `heterogeneous_dominates_uniform`, `online_shiftsafe_egai_fdr`, `online_shiftsafe_egai_mfdr`, `online_zero_alpha_death`, `tree_filtration_tower_validity`.
- **Mathematical model & clinical disclaimer**: All Lean theorems establish exact finite-sample properties on finite probability spaces and finite adaptive decision trees. Companion Python benchmarks in `deliverable/` run strictly on reproducible synthetic multi-hospital and online stream simulations (`seed = 20261213`). **No human clinical deployment or medical validation is claimed.**
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences, zero compiler warnings, and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `ShiftSafeFDR.lean`, `ShiftSafeFDR/Defs.lean`, `ShiftSafeFDR/Batch.lean`, `ShiftSafeFDR/Online.lean`). `Challenge.lean` intentionally contains **10 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (10 declarations)
lake comparator --config comparator.json

# 3. Run standalone exact-rational Python tests (6 groups + 14 adversarial mutations) and synthetic benchmarks
python3 -B deliverable/test_shiftsafe_fdr.py
python3 -B deliverable/benchmark_shiftsafe.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Standalone exact-rational Python implementation: [`deliverable/shiftsafe_fdr.py`](deliverable/shiftsafe_fdr.py)
- Exact test suite & synthetic multi-site/online benchmarks: [`deliverable/test_shiftsafe_fdr.py`](deliverable/test_shiftsafe_fdr.py), [`deliverable/benchmark_shiftsafe.py`](deliverable/benchmark_shiftsafe.py), [`deliverable/benchmark_summary.json`](deliverable/benchmark_summary.json)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
