#!/usr/bin/env python3
"""Reproducible synthetic benchmarks for ShiftSafe-eBH & ShiftSafe-e-GAI (#17B).

Exports `deliverable/benchmark_summary.json` covering:
  (A) Multi-hospital clinical screening under heterogeneous prevalence shift rho_j in [0.4, 2.5];
  (B) Finite-sample adaptive shift estimator (unknown prevalence, Theorem 5) vs naive plug-in;
  (C) Online AI-agent streaming safety gate under time-varying shift & adaptive stopping time tau.

DISCLAIMER: Synthetic statistical simulations only; not clinically validated.
"""

from __future__ import annotations

import json
import math
import pathlib
import random
from fractions import Fraction
from typing import Dict, List

from shiftsafe_fdr import OnlineShiftSafeEGAI, adaptive_shiftsafe_ebh, fdp, shiftsafe_ebh


def run_benchmarks(seed: int = 20261213) -> Dict[str, object]:
    rng = random.Random(seed)
    alpha = 0.10

    # ------------------------------------------------------------------
    # Benchmark A: Multi-hospital heterogeneous prevalence shift
    # 4 hospitals x 5 patients = 20 candidates, rho_j in {0.4, 0.7, 1.2, 2.5}
    # ------------------------------------------------------------------
    site_rhos = [0.4] * 5 + [0.7] * 5 + [1.2] * 5 + [2.5] * 5
    rho_max = max(site_rhos)
    n_trials = 5000
    fdr_naive = fdr_unif = fdr_het = 0.0
    pow_unif = pow_het = 0.0
    for _ in range(n_trials):
        # Correlated common-factor shock across hospitals (arbitrary dependence!)
        shock = rng.random()
        H: List[bool] = []
        E: List[float] = []
        for rho_j in site_rhos:
            p_null = min(0.95, 0.35 * rho_j)
            is_null = rng.random() < p_null
            H.append(is_null)
            if is_null:
                # Heavy-tailed adversarial null with exact mean rho_j / p_null -> E[H_j * E_j] = rho_j
                # Put point mass at threshold with prob p_spike = min(0.25, 0.08 * rho_j) correlated via `shock`
                if shock < 0.12:
                    e_val = (rho_j / p_null) / 0.12
                else:
                    e_val = 0.0
            else:
                # Realistic strong alternative signal (mean ~ 45)
                e_val = rng.gammavariate(6.0, 7.5)
            E.append(e_val)

        R_n = shiftsafe_ebh(E, alpha)
        R_u = shiftsafe_ebh(E, alpha, rhos=[rho_max] * len(E))
        R_h = shiftsafe_ebh(E, alpha, rhos=site_rhos)
        fdr_naive += float(fdp(H, R_n))
        fdr_unif += float(fdp(H, R_u))
        fdr_het += float(fdp(H, R_h))
        n_alt = sum(1 for h in H if not h)
        if n_alt > 0:
            pow_unif += sum(1 for h, r in zip(H, R_u) if (not h) and r) / n_alt
            pow_het += sum(1 for h, r in zip(H, R_h) if (not h) and r) / n_alt

    # ------------------------------------------------------------------
    # Benchmark B: Adaptive unknown-prevalence shift estimator (Theorem 5)
    # True unknown rho_true = 2.0, estimated via Hoeffding UCB from n_cal = 120 unlabeled samples
    # with miscoverage budget delta = 0.02 -> ShiftSafe-eBH at alpha - delta = 0.08
    # ------------------------------------------------------------------
    rho_true = 2.0
    delta = 0.02
    n_cal = 120
    n_adapt_trials = 3000
    fdr_adapt = pow_adapt = fdr_plugin = 0.0
    miscov_count = 0
    for _ in range(n_adapt_trials):
        # Estimate scaled prevalence ratio rho_true = 2.0 * p_true / p_src with p_src = 0.4, p_true = 0.8
        p_true = 0.80
        p_src = 0.40
        k_null = sum(1 for _ in range(n_cal) if rng.random() < p_true)
        p_hat = k_null / n_cal
        hoeffding_rad = math.sqrt(math.log(1.0 / delta) / (2.0 * n_cal))
        U_hat = min(1.0, p_hat + hoeffding_rad) / p_src
        rho_plug = max(0.05, p_hat / p_src)
        if U_hat < rho_true:
            miscov_count += 1

        # Correlated test batch of m = 12 hypotheses
        shock = rng.random()
        H = [rng.random() < p_true for _ in range(12)]
        E = []
        for is_null in H:
            if is_null:
                E.append((rho_true / p_true) / 0.14 if shock < 0.14 else 0.0)
            else:
                E.append(rng.gammavariate(8.0, 28.0))
        R_ad = adaptive_shiftsafe_ebh(E, alpha, delta, U_hat)
        R_pl = shiftsafe_ebh(E, alpha, rhos=[rho_plug] * 12)
        fdr_adapt += float(fdp(H, R_ad))
        fdr_plugin += float(fdp(H, R_pl))
        n_alt = sum(1 for h in H if not h)
        if n_alt > 0:
            pow_adapt += sum(1 for h, r in zip(H, R_ad) if (not h) and r) / n_alt

    # ------------------------------------------------------------------
    # Benchmark C: Online streaming ShiftSafe-e-GAI (FDR & mFDR)
    # Time-varying shift rho_t in [0.7, 1.8], data-dependent stopping time tau (stop at 10th discovery or T=150)
    # ------------------------------------------------------------------
    n_stream = 3000
    T = 150
    stream_fdr_sum = stream_pow_fdr = 0.0
    stream_v_mfdr = stream_d_mfdr = stream_pow_mfdr = 0.0
    min_w_fdr = 1e9
    min_w_mfdr = 1e9
    for _ in range(n_stream):
        ctrl_fdr = OnlineShiftSafeEGAI(alpha=alpha, mode="fdr")
        ctrl_mfdr = OnlineShiftSafeEGAI(alpha=alpha, mode="mfdr")
        v_f = d_f = alt_f = tp_f = 0
        v_m = d_m = alt_m = tp_m = 0
        for t in range(1, T + 1):
            rho_t = 0.7 + 1.1 * (0.5 * (1.0 + math.sin(t / 10.0)))
            is_null = rng.random() < 0.70
            if is_null:
                # High-variance null hitting rejection threshold occasionally, exact mean rho_t / 0.70
                u = rng.random()
                e_t = (rho_t / 0.70) / 0.04 if u < 0.04 else 0.0
            else:
                e_t = rng.gammavariate(10.0, 45.0)
                alt_f += 1
                alt_m += 1
            r_f, _, w_f = ctrl_fdr.step(e_t, rho_t, gamma_t=0.05)
            r_m, _, w_m = ctrl_mfdr.step(e_t, rho_t, gamma_t=0.10)
            min_w_fdr = min(min_w_fdr, w_f)
            min_w_mfdr = min(min_w_mfdr, w_m)
            if r_f:
                d_f += 1
                if is_null:
                    v_f += 1
                else:
                    tp_f += 1
            if r_m:
                d_m += 1
                if is_null:
                    v_m += 1
                else:
                    tp_m += 1
            if d_f >= 10:  # Adaptive data-dependent stopping time!
                break
        stream_fdr_sum += v_f / max(1, d_f)
        stream_v_mfdr += v_m
        stream_d_mfdr += max(1, d_m)
        if alt_f > 0:
            stream_pow_fdr += tp_f / alt_f
            stream_pow_mfdr += tp_m / alt_m

    summary = {
        "seed": seed,
        "target_alpha": alpha,
        "benchmark_A_multi_hospital_heterogeneous_shift": {
            "n_trials": n_trials,
            "m_candidates": len(site_rhos),
            "site_rho_range": [min(site_rhos), max(site_rhos)],
            "naive_ebh_fdr": round(fdr_naive / n_trials, 5),
            "uniform_worst_case_fdr": round(fdr_unif / n_trials, 5),
            "uniform_worst_case_power_pct": round(100.0 * pow_unif / n_trials, 2),
            "heterogeneous_shiftsafe_fdr": round(fdr_het / n_trials, 5),
            "heterogeneous_shiftsafe_power_pct": round(100.0 * pow_het / n_trials, 2),
            "power_gain_pct_pts": round(100.0 * (pow_het - pow_unif) / n_trials, 2),
        },
        "benchmark_B_adaptive_unknown_prevalence_theorem5": {
            "n_trials": n_adapt_trials,
            "rho_true": rho_true,
            "delta_budget": delta,
            "n_unlabeled_cal": n_cal,
            "empirical_miscoverage_rate": round(miscov_count / n_adapt_trials, 5),
            "naive_plugin_fdr": round(fdr_plugin / n_adapt_trials, 5),
            "adaptive_shiftsafe_fdr": round(fdr_adapt / n_adapt_trials, 5),
            "adaptive_shiftsafe_power_pct": round(100.0 * pow_adapt / n_adapt_trials, 2),
        },
        "benchmark_C_online_shiftsafe_egai_stopping_time": {
            "n_streams": n_stream,
            "horizon_T": T,
            "rho_t_range": [0.7, 1.8],
            "egai_fdr_anytime_fdr": round(stream_fdr_sum / n_stream, 5),
            "egai_fdr_power_pct": round(100.0 * stream_pow_fdr / n_stream, 2),
            "egai_fdr_min_wealth": round(min_w_fdr, 8),
            "egai_mfdr_anytime_mfdr": round(stream_v_mfdr / stream_d_mfdr, 5),
            "egai_mfdr_power_pct": round(100.0 * stream_pow_mfdr / n_stream, 2),
            "egai_mfdr_min_wealth": round(min_w_mfdr, 8),
        },
    }
    out = pathlib.Path(__file__).resolve().parent / "benchmark_summary.json"
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    print(json.dumps(run_benchmarks(), indent=2))
