#!/usr/bin/env python3
"""ShiftSafe-eBH & ShiftSafe-e-GAI: Finite-Sample Prevalence-Shift Robust FDR Control.

Standalone pure-Python reference implementation (exact Fraction + float API) matching the
10 Lean 4.36.0 theorems in `ShiftSafeFDR/Defs.lean`, `Batch.lean`, and `Online.lean`
(Copyright 2026 Romain Kocupyr, Apache-2.0).

DISCLAIMER: Mathematical statistics research software for finite-sample FDR control and
synthetic benchmarks. NOT a medical device and NOT clinically validated.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Dict, List, Optional, Sequence, Tuple, Union

Num = Union[int, float, Fraction]


def fdp(H: Sequence[bool], R: Sequence[bool]) -> Fraction:
    """Exact False Discovery Proportion V / max(1, |R|) in Fraction arithmetic."""
    v = sum(1 for h, r in zip(H, R) if h and r)
    d = sum(1 for r in R if r)
    return Fraction(v, max(1, d))


def is_shiftsafe_self_consistent(
    alpha: Num,
    rhos: Sequence[Num],
    weights: Sequence[Num],
    e_vals: Sequence[Num],
    R: Sequence[bool],
) -> bool:
    """Matches Lean `IsShiftSafeSelfConsistent`: m * rho_j <= alpha * w_j * |R| * E_j for all j in R."""
    m = len(e_vals)
    d = sum(1 for r in R if r)
    for j in range(m):
        if R[j]:
            if m * rhos[j] > alpha * weights[j] * d * e_vals[j]:
                return False
    return True


def shiftsafe_ebh(
    e_vals: Sequence[Num],
    alpha: Num,
    rhos: Optional[Sequence[Num]] = None,
    weights: Optional[Sequence[Num]] = None,
) -> List[bool]:
    """Maximal self-consistent weighted ShiftSafe-eBH (exact in Fraction or float).

    Matches Theorems 1, 2, 3, and 6 (`IsShiftSafeEbh`).
    """
    m = len(e_vals)
    if m == 0:
        return []
    one = Fraction(1) if isinstance(alpha, Fraction) else 1.0
    if rhos is None:
        rhos = [one] * m
    if weights is None:
        weights = [one] * m
    if any(r <= 0 for r in rhos):
        raise ValueError("All shift bounds rho_j must be strictly positive.")
    if any(w < 0 for w in weights):
        raise ValueError("All weights w_j must be non-negative.")

    # Effective scaled score s_j = alpha * w_j * E_j / (m * rho_j); reject j iff s_j * k >= 1
    k_star = 0
    best_R = [False] * m
    for k in range(m, 0, -1):
        cand = [alpha * weights[j] * k * e_vals[j] >= m * rhos[j] for j in range(m)]
        if sum(1 for r in cand if r) >= k:
            # Verify exact self-consistency: since |cand| >= k, if |cand| == k it's maximal!
            # Wait: check highest k with count >= k; because count(k) is monotone in k,
            # at the largest k with count(k) >= k, necessarily count(k) == k!
            k_star = k
            best_R = cand
            break
    if k_star == 0:
        return [False] * m
    assert sum(1 for r in best_R if r) == k_star
    assert is_shiftsafe_self_consistent(alpha, rhos, weights, e_vals, best_R)
    return best_R


def adaptive_shiftsafe_ebh(
    e_vals: Sequence[Num],
    alpha: Num,
    delta: Num,
    U_hat: Num,
) -> List[bool]:
    """Theorem 5 finite-sample unknown-prevalence ShiftSafe-eBH at level (alpha - delta) with plug-in U_hat."""
    if delta < 0 or delta > alpha:
        raise ValueError("Requires 0 <= delta <= alpha.")
    if U_hat <= 0:
        raise ValueError("Upper confidence bound U_hat must be strictly positive.")
    m = len(e_vals)
    return shiftsafe_ebh(e_vals=e_vals, alpha=alpha - delta, rhos=[U_hat] * m)


@dataclass
class OnlineShiftSafeEGAI:
    """Online ShiftSafe-e-GAI controller (Theorems 7, 8, and 9).

    mode='fdr': exact anytime FDR <= alpha via W_{t+1} = W_t * (1 - gamma_t) and
                phi_t = gamma_t * (D_{t-1} + 1) * W_t (zero alpha-death for gamma_t < 1).
    mode='mfdr': exact anytime mFDR <= alpha via W_{t+1} = W_t * (1 - gamma_t) + alpha * 1_{R_t & D_{t-1} >= 1}
                 with full +alpha wealth regeneration after every rejection beyond the first.
    """
    alpha: float
    mode: str = "fdr"
    wealth: float = 0.0
    discoveries: int = 0
    steps: int = 0
    budget_spent: float = 0.0

    def __post_init__(self) -> None:
        if self.alpha <= 0.0:
            raise ValueError("alpha must be strictly positive.")
        if self.mode not in ("fdr", "mfdr"):
            raise ValueError("mode must be 'fdr' or 'mfdr'.")
        self.wealth = self.alpha

    def step(self, e_val: float, rho_t: float, gamma_t: float) -> Tuple[bool, float, float]:
        """Process one incoming e-value with predictable shift bound rho_t and investment fraction gamma_t."""
        if rho_t <= 0.0:
            raise ValueError("rho_t must be strictly positive.")
        if not (0.0 <= gamma_t < 1.0):
            raise ValueError("gamma_t must satisfy 0 <= gamma_t < 1 for zero alpha-death.")
        if e_val < 0.0:
            raise ValueError("e_val must be non-negative.")

        if self.mode == "fdr":
            phi_t = gamma_t * (self.discoveries + 1) * self.wealth
            rejected = (phi_t * e_val >= rho_t)
            self.budget_spent += phi_t / (self.discoveries + 1)
            self.wealth = self.wealth * (1.0 - gamma_t)
        else:
            phi_t = gamma_t * self.wealth
            rejected = (phi_t * e_val >= rho_t)
            self.budget_spent += phi_t
            reward = self.alpha if (rejected and self.discoveries >= 1) else 0.0
            self.wealth = self.wealth * (1.0 - gamma_t) + reward

        if rejected:
            self.discoveries += 1
        self.steps += 1
        return rejected, phi_t, self.wealth


@dataclass(frozen=True)
class TreeNode:
    """Explicit finite branching tree matching Lean `OnlineTree K` (Theorem 10)."""
    is_stop: bool
    pi: Tuple[Fraction, ...] = ()
    H: Tuple[bool, ...] = ()
    E: Tuple[Fraction, ...] = ()
    R: Tuple[bool, ...] = ()
    rho: Fraction = Fraction(1)
    phi: Fraction = Fraction(0)
    children: Tuple["TreeNode", ...] = ()


def verify_tree_fdr_exact(node: TreeNode, W: Fraction, V: Fraction = Fraction(0), D: int = 0) -> Tuple[bool, Fraction]:
    """Exact Fraction verification of Lean `TreeFdrValid` and `treeFdp` (Theorem 10 Part 1)."""
    if node.is_stop:
        return (W >= 0), V / Fraction(max(1, D))
    if not (all(p >= 0 for p in node.pi) and sum(node.pi) == 1):
        return False, Fraction(0)
    if not (node.rho > 0 and node.phi >= 0 and all(e >= 0 for e in node.E)):
        return False, Fraction(0)
    for r, e in zip(node.R, node.E):
        if r and node.phi * e < node.rho:
            return False, Fraction(0)
    if sum(p * ((1 if h else 0) * e) for p, h, e in zip(node.pi, node.H, node.E)) > node.rho:
        return False, Fraction(0)
    cost = node.phi / Fraction(D + 1)
    if cost > W:
        return False, Fraction(0)
    exp_fdp = Fraction(0)
    for p, h, r, child in zip(node.pi, node.H, node.R, node.children):
        ok, child_fdp = verify_tree_fdr_exact(
            child, W - cost, V + Fraction(1 if (h and r) else 0), D + (1 if r else 0)
        )
        if not ok:
            return False, Fraction(0)
        exp_fdp += p * child_fdp
    return True, exp_fdp


def verify_tree_mfdr_exact(
    node: TreeNode, alpha: Fraction, W: Fraction, V: Fraction = Fraction(0), D: int = 0
) -> Tuple[bool, Fraction]:
    """Exact Fraction verification of Lean `TreeMfdrValid` and `treeMfdrExcess` (Theorem 10 Part 2)."""
    if node.is_stop:
        return (W >= 0), V - alpha * Fraction(max(1, D))
    if not (all(p >= 0 for p in node.pi) and sum(node.pi) == 1):
        return False, Fraction(0)
    if not (node.rho > 0 and node.phi >= 0 and all(e >= 0 for e in node.E)):
        return False, Fraction(0)
    for r, e in zip(node.R, node.E):
        if r and node.phi * e < node.rho:
            return False, Fraction(0)
    if sum(p * ((1 if h else 0) * e) for p, h, e in zip(node.pi, node.H, node.E)) > node.rho:
        return False, Fraction(0)
    if node.phi > W:
        return False, Fraction(0)
    exp_exc = Fraction(0)
    for p, h, r, child in zip(node.pi, node.H, node.R, node.children):
        reward = alpha if (r and D >= 1) else Fraction(0)
        ok, child_exc = verify_tree_mfdr_exact(
            child, alpha, W - node.phi + reward, V + Fraction(1 if (h and r) else 0), D + (1 if r else 0)
        )
        if not ok:
            return False, Fraction(0)
        exp_exc += p * child_exc
    return True, exp_exc
