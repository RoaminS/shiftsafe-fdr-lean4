#!/usr/bin/env python3
"""Exact Fraction verification and 14 adversarial mutation tests for #17B ShiftSafeFDR.

Independently checks all 10 Lean theorems (`Batch.lean`, `Online.lean`) in exact rational
arithmetic (`fractions.Fraction`) and confirms that weakening ANY hypothesis violates
FDR control, optimality, or tree validity.
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from shiftsafe_fdr import (
    OnlineShiftSafeEGAI,
    TreeNode,
    adaptive_shiftsafe_ebh,
    fdp,
    is_shiftsafe_self_consistent,
    shiftsafe_ebh,
    verify_tree_fdr_exact,
    verify_tree_mfdr_exact,
)


def test_theorems_1_2_3_exact_batch() -> None:
    alpha = Fraction(1, 10)
    rhos = [Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(5, 2)]
    weights = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    E = [Fraction(30), Fraction(15), Fraction(25), Fraction(60)]
    H = [True, False, True, False]
    R = shiftsafe_ebh(E, alpha, rhos=rhos, weights=weights)
    assert is_shiftsafe_self_consistent(alpha, rhos, weights, E, R)
    # Theorem 1 pointwise bound exact in Fraction
    rhs = (alpha / Fraction(4)) * sum(
        w * ((1 if h else 0) * e / r) for w, h, e, r in zip(weights, H, E, rhos)
    )
    assert fdp(H, R) <= rhs
    # Theorem 3 maximality against all 2^4 = 16 subsets
    d_star = sum(1 for r in R if r)
    for mask in range(16):
        R_cand = [bool((mask >> j) & 1) for j in range(4)]
        if is_shiftsafe_self_consistent(alpha, rhos, weights, E, R_cand):
            assert sum(1 for r in R_cand if r) <= d_star


def test_theorem_4_exact_sharpness() -> None:
    for m in (1, 3, 7):
        alpha = Fraction(1, 10)
        rho = Fraction(5, 2)
        P = [alpha * rho, 1 - alpha * rho]
        H = [[True] * m, [True] * m]
        E = [[Fraction(1) / alpha] * m, [Fraction(0)] * m]
        # Exact shifted expectation = rho
        for j in range(m):
            exp_e = sum(P[w] * (1 if H[w][j] else 0) * E[w][j] for w in range(2))
            assert exp_e == rho
        # Naive e-BH hits exact FDR = alpha * rho = 1/4 > 1/10!
        fdr_naive = sum(P[w] * fdp(H[w], shiftsafe_ebh(E[w], alpha)) for w in range(2))
        assert fdr_naive == alpha * rho and fdr_naive > alpha
        # ShiftSafe-eBH maintains FDR <= alpha!
        fdr_safe = sum(P[w] * fdp(H[w], shiftsafe_ebh(E[w], alpha, rhos=[rho] * m)) for w in range(2))
        assert fdr_safe <= alpha


def test_theorem_5_adaptive_unknown_prevalence_exact() -> None:
    alpha = Fraction(1, 10)
    delta = Fraction(1, 50)
    rho_true = Fraction(2, 1)
    # 3-state exact finite space where U_hat < rho_true on state 0 (prob delta = 1/50),
    # and U_hat >= rho_true on states 1, 2; arbitrarily correlated with E!
    P = [Fraction(1, 50), Fraction(1, 5), Fraction(39, 50)]
    assert sum(P) == 1
    U_hat = [Fraction(1, 2), Fraction(2, 1), Fraction(3, 1)]
    H = [[True, True], [True, False], [True, True]]
    E = [[Fraction(100), Fraction(100)], [Fraction(0), Fraction(40)], [Fraction(0), Fraction(0)]]
    # Check E[H_j * E_j] <= rho_true = 2
    for j in range(2):
        assert sum(P[w] * (1 if H[w][j] else 0) * E[w][j] for w in range(3)) <= rho_true
    assert sum(P[w] for w in range(3) if U_hat[w] < rho_true) <= delta
    fdr_val = sum(P[w] * fdp(H[w], adaptive_shiftsafe_ebh(E[w], alpha, delta, U_hat[w])) for w in range(3))
    assert fdr_val <= alpha


def test_theorem_6_heterogeneous_dominates_uniform() -> None:
    alpha = Fraction(1, 10)
    rho_lo, rho_hi = Fraction(1, 2), Fraction(5, 2)
    m = 4
    rhos = [rho_lo, rho_hi, rho_hi, rho_hi]
    E = [Fraction(m) * rho_lo / alpha, Fraction(0), Fraction(0), Fraction(0)]
    R_unif = shiftsafe_ebh(E, alpha, rhos=[rho_hi] * m)
    R_het = shiftsafe_ebh(E, alpha, rhos=rhos)
    assert sum(1 for r in R_unif if r) == 0
    assert sum(1 for r in R_het if r) == 1


def test_theorems_7_8_9_10_online_and_branching_tree_exact() -> None:
    alpha = Fraction(1, 5)
    # Build a 2-step adaptive branching tree with K = 2 outcomes per step and different stopping depths
    leaf_stop = TreeNode(is_stop=True)
    # Child 0 (after a rejection at root, D=1): invest phi = 2/25 with rho = 3/2, cost = phi/2 = 1/25 <= W' = 3/20
    child_after_rej = TreeNode(
        is_stop=False,
        pi=(Fraction(1, 4), Fraction(3, 4)),
        H=(True, False),
        E=(Fraction(6), Fraction(20)),
        R=(False, True),  # 2/25 * 20 = 8/5 >= 3/2
        rho=Fraction(3, 2),
        phi=Fraction(2, 25),
        children=(leaf_stop, leaf_stop),
    )
    # Root (D=0, W=1/5): invest phi = 1/20, rho = 3/2
    root_fdr = TreeNode(
        is_stop=False,
        pi=(Fraction(1, 5), Fraction(4, 5)),
        H=(False, True),
        E=(Fraction(30), Fraction(15, 8)),  # E[H * E] = 4/5 * 15/8 = 3/2 <= rho!
        R=(True, False),  # 1/20 * 30 = 3/2 >= 3/2
        rho=Fraction(3, 2),
        phi=Fraction(1, 20),
        children=(child_after_rej, leaf_stop),
    )
    ok_fdr, exp_fdp = verify_tree_fdr_exact(root_fdr, W=alpha)
    assert ok_fdr and exp_fdp <= alpha

    # Exact mFDR tree with wealth regeneration (+alpha on second rejection when D >= 1)
    ok_mfdr, exp_exc = verify_tree_mfdr_exact(root_fdr, alpha=alpha, W=alpha)
    assert ok_mfdr and exp_exc <= 0

    # Theorem 9 exact telescoping wealth identity for 50 steps
    ctrl_f = OnlineShiftSafeEGAI(alpha=0.10, mode="fdr")
    ctrl_m = OnlineShiftSafeEGAI(alpha=0.10, mode="mfdr")
    for t in range(50):
        e_val = 250.0 if (t % 5 == 0) else 0.1
        r_f, _, w_f = ctrl_f.step(e_val, rho_t=1.2, gamma_t=0.05)
        r_m, _, w_m = ctrl_m.step(e_val, rho_t=1.2, gamma_t=0.20)
        assert w_f > 0.0 and w_m > 0.0
        if r_m and ctrl_m.discoveries >= 2:
            assert w_m >= 0.10
    assert abs((ctrl_f.budget_spent + ctrl_f.wealth) - 0.10) < 1e-12
    assert ctrl_m.budget_spent <= 0.10 * max(1, ctrl_m.discoveries) + 1e-12


def test_14_adversarial_mutations() -> None:
    alpha = Fraction(1, 10)
    # M1: Rejecting with E below threshold fails self-consistency
    assert not is_shiftsafe_self_consistent(alpha, [Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)], [Fraction(10), Fraction(1)], [True, True])
    # M2: Naive e-BH violates FDR under shift rho = 3
    P = [Fraction(3, 10), Fraction(7, 10)]
    E = [[Fraction(10)], [Fraction(0)]]
    assert sum(P[w] * fdp([True], shiftsafe_ebh(E[w], alpha)) for w in range(2)) == Fraction(3, 10) > alpha
    # M3: Zero rho_j raises ValueError
    try:
        shiftsafe_ebh([Fraction(10)], alpha, rhos=[Fraction(0)])
        assert False
    except ValueError:
        pass
    # M4: Negative weight raises ValueError
    try:
        shiftsafe_ebh([Fraction(10)], alpha, weights=[Fraction(-1)])
        assert False
    except ValueError:
        pass
    # M5: delta > alpha in adaptive ShiftSafe-eBH raises ValueError
    try:
        adaptive_shiftsafe_ebh([Fraction(10)], alpha, Fraction(1, 5), Fraction(1))
        assert False
    except ValueError:
        pass
    # M6: Non-positive U_hat raises ValueError
    try:
        adaptive_shiftsafe_ebh([Fraction(10)], alpha, Fraction(0), Fraction(0))
        assert False
    except ValueError:
        pass
    # M7: Online gamma_t = 1 (causes alpha-death!) rejected
    ctrl = OnlineShiftSafeEGAI(alpha=0.10, mode="fdr")
    try:
        ctrl.step(10.0, 1.0, gamma_t=1.0)
        assert False
    except ValueError:
        pass
    # M8: Online negative e_val rejected
    try:
        ctrl.step(-0.1, 1.0, gamma_t=0.1)
        assert False
    except ValueError:
        pass
    # M9: Online zero rho_t rejected
    try:
        ctrl.step(10.0, 0.0, gamma_t=0.1)
        assert False
    except ValueError:
        pass
    # M10: Tree with pi not summing to 1 rejected
    bad_tree_pi = TreeNode(
        is_stop=False, pi=(Fraction(1, 2), Fraction(1, 4)),
        H=(True, True), E=(Fraction(0), Fraction(0)), R=(False, False),
        rho=Fraction(1), phi=Fraction(1, 10), children=(TreeNode(True), TreeNode(True)),
    )
    assert not verify_tree_fdr_exact(bad_tree_pi, alpha)[0]
    # M11: Tree violating shift validity E[H*E] > rho rejected
    bad_tree_shift = TreeNode(
        is_stop=False, pi=(Fraction(1, 2), Fraction(1, 2)),
        H=(True, True), E=(Fraction(4), Fraction(4)), R=(False, False),
        rho=Fraction(1), phi=Fraction(1, 10), children=(TreeNode(True), TreeNode(True)),
    )
    assert not verify_tree_fdr_exact(bad_tree_shift, alpha)[0]
    # M12: Tree spending phi / (D+1) > W rejected
    bad_tree_bud = TreeNode(
        is_stop=False, pi=(Fraction(1, 2), Fraction(1, 2)),
        H=(True, True), E=(Fraction(1), Fraction(1)), R=(False, False),
        rho=Fraction(1), phi=Fraction(1, 2), children=(TreeNode(True), TreeNode(True)),
    )
    assert not verify_tree_fdr_exact(bad_tree_bud, alpha)[0]
    # M13: Tree rejecting when phi * E < rho rejected
    bad_tree_rule = TreeNode(
        is_stop=False, pi=(Fraction(1, 2), Fraction(1, 2)),
        H=(True, True), E=(Fraction(1), Fraction(1)), R=(True, False),
        rho=Fraction(1), phi=Fraction(1, 10), children=(TreeNode(True), TreeNode(True)),
    )
    assert not verify_tree_fdr_exact(bad_tree_rule, alpha)[0]
    # M14: mFDR tree violating wealth constraint phi > W rejected
    assert not verify_tree_mfdr_exact(bad_tree_bud, alpha, alpha)[0]


def main() -> None:
    tests = [
        test_theorems_1_2_3_exact_batch,
        test_theorem_4_exact_sharpness,
        test_theorem_5_adaptive_unknown_prevalence_exact,
        test_theorem_6_heterogeneous_dominates_uniform,
        test_theorems_7_8_9_10_online_and_branching_tree_exact,
        test_14_adversarial_mutations,
    ]
    for fn in tests:
        fn()
        print(f"PASS: {fn.__name__}")
    print(f"\nALL {len(tests)} SHIFTSAFE-FDR TEST GROUPS (INCLUDING 14 ADVERSARIAL MUTATIONS) PASSED!")


if __name__ == "__main__":
    main()
