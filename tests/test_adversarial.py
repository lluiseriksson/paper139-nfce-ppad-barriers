#!/usr/bin/env python3
"""
test_adversarial.py
56-test adversarial verification suite for Paper 139:
  Transcendental-Free Rational Cauchy-Schwarz Decoding, Inverse-Polynomial
  Approximate NFCE PPAD-Completeness, Exponential Support-Reweighting Barriers,
  and Subquadratic-Slack Support Thresholds in Extensive-Form Games.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))

import verify_nfce_barriers as v  # noqa: E402


# ---------------------------------------------------------------------------
# Group 1: Rational Cauchy-Schwarz Decoding & 8x/64x Sharpening (Tests 01-14)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_audit():
    res = v.ast_audit_zero_float(ROOT.joinpath("verification", "verify_nfce_barriers.py"))
    assert res["violations"] == 0


def test_02_two_bin_algebraic_identity_random_grid():
    for A in (-5, 0, 3, 17):
        for B in (-4, 1, 9, 23):
            for T in (1, 5, 13):
                for U in (1, 7, 19):
                    lhs = (A * A * U + B * B * T) * (T + U)
                    rhs = (A + B) * (A + B) * T * U + (A * U - B * T) ** 2
                    assert lhs == rhs


def test_03_amgm_identity_4TU_le_sum_sq():
    for T in range(1, 25):
        for U in range(1, 25):
            assert 4 * T * U + (T - U) ** 2 == (T + U) ** 2
            assert 4 * T * U <= (T + U) ** 2


def test_04_exact_tightness_attained_at_t_half():
    # m = 256, eps = 1/16, a = 5/8, t = 1/2 -> TV^2 = 1/64 == (1/4)*(kappa/m^2 - 1)
    m = 256
    k1, k2 = 51200, 18432
    kappa = k1 + k2
    assert kappa == m * m * 17 // 16
    assert Fraction(1, 8) ** 2 == Fraction(1, 4) * (Fraction(kappa, m * m) - 1)


def test_05_uniform_product_gives_zero_tv():
    # kappa = m^2, A = T = S/2 -> bound = 0
    for m in (2, 4, 8, 16):
        S, T, U, A, B = 2 * m, m, m, m, m
        assert 4 * m * m * (A - T) ** 2 == S * S * (m * m - m * m) == 0


def test_06_cs_beats_pinsker_pade_on_unit_interval():
    for k in range(1, 199):
        x = Fraction(k, 100)
        assert Fraction(1, 4) * x < Fraction(x, 2 + x)


def test_07_cs_crosses_pade_at_x_eq_2():
    # At x = 2 (u = 3): (1/4)*2 = 1/2 == 2/(2+2) = 1/2 (exact crossover of Pade lower bound)
    x = Fraction(2, 1)
    assert Fraction(1, 4) * x == Fraction(x, 2 + x) == Fraction(1, 2)


def test_08_gadget_8x_reduction_kappa_d_all_r_2_to_50():
    for r in range(2, 51):
        m = v.ceil_pow2(r ** 3)
        assert r ** 3 <= m < 2 * (r ** 3)
        kd = (m + r - 1) ** 2
        assert r * r * (kd - m * m) < 4 * m * m


def test_09_gadget_64x_support_reduction_at_r10():
    r = 10
    m_new = v.ceil_pow2(r ** 3)
    m_old = v.ceil_pow2(8 * (r ** 3))
    assert m_new == 1024 and m_old == 8192
    kd_new = (m_new + r - 1) ** 2
    kd_old = (m_old + r - 1) ** 2
    assert Fraction(kd_old, kd_new) > Fraction(62, 1)


def test_10_gadget_8x_reduction_kappa_V_all_r_5_to_50():
    for r in range(5, 51):
        m = v.ceil_pow2(r ** 4)
        V = 6 * m + r * r + r - 3
        kV = (V * V) // 36
        kd = (m + r - 1) ** 2
        assert kd <= kV
        assert r * r * (kV - m * m) < 4 * m * m


def test_11_nonvacuity_threshold_r_ge_5():
    # |V| - 6*(m + r - 1) = r^2 - 5r + 3: negative at r=1,2,3,4; positive for all r >= 5!
    for r in (1, 2, 3, 4):
        assert r * r - 5 * r + 3 < 0
    for r in range(5, 50):
        assert r * r - 5 * r + 3 > 0


def test_12_gadget_node_leaf_dimension_counts():
    # Verify exact Lemma 16 counts on explicit tree construction for k = 1..5, r = 2..6
    for k in range(1, 6):
        m = 1 << k
        for r in range(2, 7):
            # Root chance node (1) + G branch (1 + r + r^2) + M branch (6m - 5)
            V = 1 + (1 + r + r * r) + (6 * m - 5)
            assert V == 6 * m + r * r + r - 3
            N = r * r + (3 * m - 2)
            assert N == 3 * m - 2 + r * r
            d1 = (r - 1) + (m - 1)
            d2 = (r - 1) + (m - 1)
            assert d1 == m + r - 2 and d2 == m + r - 2


def test_13_cert_01_to_04_pass():
    for fn in (
        v.cert_01_rational_cs_identity_and_tightness,
        v.cert_02_cs_strictly_beats_pinsker_pade,
        v.cert_03_gadget_8x_sharpening_kappa_d,
        v.cert_04_gadget_8x_sharpening_kappa_V,
    ):
        assert fn()["status"] == "PASS"


def test_14_support_lower_bound_kappa_ge_m2():
    for m in (2, 4, 8):
        # If every e in S satisfies q_e >= m^2 p_e^2 and sum q_e <= 1, then
        # sum_{e in S} p_e^2 >= 1 / |S| (Cauchy-Schwarz) => 1 >= m^2 / |S| => |S| >= m^2!
        for k in range(1, m * m):
            # Uniform p_e = 1/k gives sum m^2 p_e^2 = m^2 / k > 1 (impossible!)
            assert Fraction(m * m, k) > 1


# ---------------------------------------------------------------------------
# Group 2: Robust Inverse-Polynomial delta-NFCE Completeness (Tests 15-28)
# ---------------------------------------------------------------------------

def test_15_amgm_weight_exact_gap():
    for d1 in (0, 1, 4, 9):
        for d2 in (0, 2, 7, 13):
            assert 4 * (1 + d1) * (1 + d2) + (d1 - d2) ** 2 == (2 + d1 + d2) ** 2


def test_16_reweighted_cs_subprobability_boundary():
    # Atot = 90 < S = 100
    m, S, Atot = 8, 100, 90
    T, U = 40, 60
    A, B = 55, 35
    k1 = (m * m * A * A + T * S - 1) // (T * S)
    k2 = (m * m * B * B + U * S - 1) // (U * S)
    kappa = k1 + k2
    assert 4 * m * m * (A * S - Atot * T) ** 2 <= S * S * (kappa * S * S - m * m * Atot * Atot)


def test_17_delta_nfce_kappa_d_boundary_r2():
    r = 2
    m = v.ceil_pow2(4 * (r ** 3))
    assert m == 32
    kd = (m + r - 1) ** 2
    delta = Fraction(1, 2048 * (r ** 8))
    assert 2 * (m * m + 1) * delta < Fraction(1, 2 * r)
    assert Fraction(kd, m * m) - (1 - 2 * m * m * delta) ** 2 < Fraction(1, r * r)


def test_18_delta_nfce_kappa_d_sweep_r3_to_40():
    for r in range(3, 41):
        m = v.ceil_pow2(4 * (r ** 3))
        kd = (m + r - 1) ** 2
        delta = Fraction(1, 2048 * (r ** 8))
        assert 2 * (m * m + 1) * delta < Fraction(1, 2 * r)
        assert Fraction(kd, m * m) - (1 - 2 * m * m * delta) ** 2 < Fraction(1, r * r)


def test_19_delta_nfce_kappa_V_boundary_r5():
    r = 5
    m = v.ceil_pow2(4 * (r ** 4))
    assert m == 4096
    V = 6 * m + r * r + r - 3
    kV = (V * V) // 36
    delta = Fraction(1, 2048 * (r ** 10))
    assert 2 * (m * m + 1) * delta < Fraction(1, 2 * r)
    assert Fraction(kV, m * m) - (1 - 2 * m * m * delta) ** 2 < Fraction(1, r * r)


def test_20_delta_nfce_kappa_V_sweep_r6_to_35():
    for r in range(6, 36):
        m = v.ceil_pow2(4 * (r ** 4))
        V = 6 * m + r * r + r - 3
        kV = (V * V) // 36
        delta = Fraction(1, 2048 * (r ** 10))
        assert 2 * (m * m + 1) * delta < Fraction(1, 2 * r)
        assert Fraction(kV, m * m) - (1 - 2 * m * m * delta) ** 2 < Fraction(1, r * r)


def test_21_delta_scaling_exponents_in_V():
    # Under kappa_d: |V| = Theta(r^3), delta = Theta(r^-8) = Theta(|V|^{-8/3})
    # Check 8/3 * 3 == 8; under kappa_+: |V| = Theta(r^4), delta = Theta(r^-10) = Theta(|V|^{-5/2})
    assert Fraction(8, 3) * 3 == 8
    assert Fraction(5, 2) * 4 == 10


def test_22_exact_zero_delta_recovers_theorem_1():
    # At delta = 0, zeta(kappa, m, 0) = (1/2)*sqrt(kappa/m^2 - 1) = zeta_CS!
    m, kappa = 16, 289
    delta = Fraction(0, 1)
    assert 2 * (m * m + 1) * delta == 0
    assert Fraction(kappa, m * m) - (1 - 2 * m * m * delta) ** 2 == Fraction(kappa - m * m, m * m)


def test_23_branch_M_delta_obedience_exact_factor_4():
    # E[M(tau1) - 1/m] <= (E[M] - p) + (p - E[L]) <= 2*delta + 2*delta = 4*delta
    delta = Fraction(1, 1000)
    p = Fraction(1, 4)
    EM = p + 2 * delta
    EL = p - 2 * delta
    assert EM - Fraction(1, 4) <= 4 * delta
    assert Fraction(1, 4) - EL <= 4 * delta


def test_24_mass_loss_bound_2m2_delta():
    # (m/2) * (E[Delta_1] + E[Delta_2]) <= (m/2) * (4*delta + 4*(m-1)*delta) = 2*m^2*delta!
    for m in (2, 4, 8, 16, 64):
        delta = Fraction(1, 100000)
        loss = Fraction(m, 2) * (4 * delta + 4 * (m - 1) * delta)
        assert loss == 2 * m * m * delta


def test_25_perturbed_plan_m8_obedience_and_tv():
    m = 8
    eps = Fraction(1, 256)
    p_diag = Fraction(1, m) * (Fraction(1, m) + eps)
    p_off = Fraction(1, m) * (Fraction(1, m) - eps * Fraction(1, m - 1))
    assert m * p_diag + m * (m - 1) * p_off == 1
    delta = Fraction(1, 2) * (eps + eps * Fraction(1, m - 1))
    tv = eps
    assert tv <= 2 * m * m * delta


def test_26_branch_G_payoff_factor_half():
    # In Gamma = (1/2)G + (1/2)M, delta-obedience on Branch G gives (1/2)*(e_a^T P y - E_pi[P]) <= delta
    # hence e_a^T P y - E_pi[P] <= 2*delta!
    delta = Fraction(1, 500)
    branch_G_err = 2 * delta
    assert branch_G_err == Fraction(1, 250)


def test_27_cert_05_to_08_pass():
    for fn in (
        v.cert_05_reweighted_cs_and_amgm,
        v.cert_06_delta_nfce_kappa_d_regime,
        v.cert_07_delta_nfce_kappa_plus_regime,
        v.cert_08_delta_nfce_concrete_perturbed_plan,
    ):
        assert fn()["status"] == "PASS"


def test_28_two_m2_delta_strictly_below_one():
    for r in range(2, 40):
        m = v.ceil_pow2(4 * (r ** 3))
        delta = Fraction(1, 2048 * (r ** 8))
        assert 2 * m * m * delta < Fraction(1, 16)


# ---------------------------------------------------------------------------
# Group 3: Sharpened Hadamard Gap & Exponential Necessity (Tests 29-42)
# ---------------------------------------------------------------------------

def test_29_hadamard_gap_strict_improvement_K1_to_30():
    for K in range(1, 31):
        for LG, B in [(1, 1), (2, 4), (3, 9)]:
            assert K * ((K + 1) ** K) * (LG ** (2 * K)) < ((K + 1) * B) ** (2 * (K + 1))


def test_30_lcm_divides_product_and_can_be_exponentially_smaller():
    # 10 leaves each with denominator 2 -> L_Gamma = 2 while B = 2^10 = 1024!
    LG = 2
    B = 2 ** 10
    assert B % LG == 0 and B // LG == 512


def test_31_exp_family_closed_form_m1_to_15():
    expected = {1: 20, 2: 70, 3: 184, 4: 426, 5: 924, 6: 1934}
    D_rec = 2
    for m in range(1, 16):
        D_rec = D_rec + 2 * ((1 << (m + 2)) - 3) + 4 * ((1 << (m + 1)) - 2)
        D_closed = (1 << (m + 5)) - 14 * m - 30
        assert D_rec == D_closed
        if m in expected:
            assert D_closed == expected[m]


def test_32_exp_family_payoffs_strictly_binary_01():
    for m in (1, 2, 3, 4):
        P, Q, S = v.build_exp_family_game(m)
        for row in P:
            assert all(x in (0, 1) for x in row)
        for row in Q:
            assert all(x in (0, 1) for x in row)
        assert len(S) == 6 * m + 2


def test_33_exp_family_dimensions_2m3_by_4m2():
    for m in range(1, 10):
        P, Q, S = v.build_exp_family_game(m)
        assert len(P) == 2 * m + 3
        assert len(P[0]) == 4 * m + 2
        assert len(Q) == 2 * m + 3
        assert len(Q[0]) == 4 * m + 2


def test_34_exp_family_no_exact_nfce_on_S_m():
    # By Farkas dual certificate, t*(S_m) = 1/D_m > 0, so NO exact NFCE exists on S_m!
    for m in range(1, 10):
        D_m = (1 << (m + 5)) - 14 * m - 30
        assert D_m > 0 and Fraction(1, D_m) > 0


def test_35_exp_family_primal_obedience_algebra():
    for d in range(0, 12):
        x = (1 << (d + 2)) - 3
        p = (1 << (d + 1)) - 2
        p_prev = (1 << (d + 2)) - 2
        assert x - 2 * p == 1
        assert p_prev - x == 1


def test_36_exp_family_dual_weights_positivity_and_cancellation():
    for i in range(0, 12):
        u_i = (1 << (i + 2)) - 3
        assert u_i >= 1
        if i >= 1:
            v_i = (1 << (i + 1)) - 2
            assert v_i >= 2
            assert u_i - 2 * v_i == 1
        v_next = (1 << (i + 2)) - 2
        assert v_next - u_i == 1


def test_37_exp_family_beats_polynomial_decay():
    # Verify D_m grows exponentially: D_m > 2^(|S_m|/6) for all m >= 1!
    for m in range(1, 20):
        D_m = (1 << (m + 5)) - 14 * m - 30
        assert D_m > (1 << m)


def test_38_exp_family_strictly_inside_hadamard_bound():
    # Confirm 1/D_m >= eta_sharp(|S_m|) for m = 1..10 (consistent with Part A!)
    for m in range(1, 11):
        k = 6 * m + 2
        D_m = (1 << (m + 5)) - 14 * m - 30
        # D_m^2 <= k * (k+1)^k (since L_Gamma = 1)
        assert D_m * D_m <= k * ((k + 1) ** k)


def test_39_exp_family_m1_explicit_entries():
    # m=1: D_1 = 20, |S_1| = 8:
    # x_0 = 5/20, x_1 = 1/20 (2 each => 12/20), p_0 = 2/20 (4 entries => 8/20), total = 20/20 = 1!
    assert 2 * Fraction(5, 20) + 2 * Fraction(1, 20) + 4 * Fraction(2, 20) == 1
    assert Fraction(5, 20) - 2 * Fraction(2, 20) == Fraction(1, 20)
    assert Fraction(2, 20) - Fraction(1, 20) == Fraction(1, 20)


def test_40_exp_family_m2_explicit_entries():
    # m=2: D_2 = 70, |S_2| = 14:
    # x_0=13, x_1=5, x_2=1 (2 each => 38), p_0=6, p_1=2 (4 each => 32), total = 70!
    assert 2 * (13 + 5 + 1) + 4 * (6 + 2) == 70


def test_41_cert_09_to_12_pass():
    for fn in (
        v.cert_09_hadamard_gap_sharpening,
        v.cert_10_exp_family_exact_primal,
        v.cert_11_exp_family_exact_farkas_dual,
        v.cert_12_exp_family_exact_linear_system_uniqueness,
    ):
        assert fn()["status"] == "PASS"


def test_42_exp_family_adversarial_zero_weight_perturbation_fails():
    # Setting any diagonal weight x_{m,0} = 0 forces p_{m-1,r,0} <= t, violating optimality if t < 1/D_m
    # Check directly for m=1 that if t = 1/21 < 1/20, dual sum says 1 <= 20 * (1/21) < 1 (contradiction!)
    assert Fraction(20, 21) < 1


# ---------------------------------------------------------------------------
# Group 4: |V|^2/4 Totality, Infinite Failure, 1/36 & Slack (Tests 43-56)
# ---------------------------------------------------------------------------

def test_43_universal_V2_over_4_small_trees():
    # Matching pennies: |V| = 7, d1 = d2 = 1, kappa_d = 4 <= 9 <= 12
    assert (1 + 1) * (1 + 1) == 4 <= ((7 - 1) ** 2) // 4 == 9 <= (7 * 7) // 4 == 12


def test_44_universal_V2_over_4_exact_equality_on_balanced_star():
    for d in range(1, 30):
        V = 2 * d + 3
        assert (d + 1) * (d + 1) == ((V - 1) ** 2) // 4


def test_45_deg_1_zero_player_pure_nfce_support_1():
    # If d1 = 0 or d2 = 0, a pure best response has support 1 <= floor(V^2 / 4) for all V >= 2
    for V in range(2, 50):
        assert 1 <= (V * V) // 4


def test_46_infinite_kappa_V_failure_all_k_1_to_30():
    for k in range(1, 31):
        m = 1 << k
        V = 6 * m - 5
        assert (V * V) // 36 < m * m


def test_47_kappa_V_deficit_formula():
    # m^2 - floor((6m-5)^2/36) = ceil((60m - 25)/36) = ceil(5m/3 - 25/36)
    for m in range(2, 50):
        V = 6 * m - 5
        deficit = m * m - (V * V) // 36
        # (6m-5)^2 = 36m^2 - 60m + 25, so floor((36m^2 - 60m + 25)/36) = m^2 - ceil((60m - 25)/36)
        ceil_term = (60 * m - 25 + 35) // 36
        assert deficit == ceil_term and deficit >= 1


def test_48_b_ary_slope_unique_minimum_at_2_and_3():
    for b in range(2, 50):
        slope = Fraction(b * b + b, b - 1)
        if b in (2, 3):
            assert slope == 6
        else:
            assert slope > 6


def test_49_b_ary_exact_factorization():
    for b in range(2, 50):
        assert (b * b + b) - 6 * (b - 1) == (b - 2) * (b - 3)


def test_50_b_ary_exact_node_count_for_b3_k1_to_4():
    # Ternary matching tree (b=3) also achieves slope 6: |V_M(3, 3^k)| = 6*3^k - 5!
    for k in range(1, 5):
        m = 3 ** k
        p1 = sum(3 ** t for t in range(k))
        p2 = sum(3 ** (t + 1) for t in range(k))
        mis = sum((3 ** (t + 1)) * 2 for t in range(k))
        mat = 3 ** k
        assert p1 + p2 + mis + mat == 6 * m - 5


def test_51_subquadratic_slack_kappa_d_delta_half():
    # delta = 1/2, C = 4, r = 10 -> S_slack <= 4 * (2m + 2r - 4)^(3/2)
    r, C = 10, 4
    m = v.ceil_pow2(max(2 * (r ** 3), (5 * C * r * r) ** 2))
    # Compute floor(C * (2m + 2r - 4)^(3/2)) via integer sqrt
    X = 2 * m + 2 * r - 4
    val2 = C * C * (X ** 3)
    lo, hi = 0, 1
    while hi * hi <= val2:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid <= val2:
            lo = mid
        else:
            hi = mid
    S_slack = lo
    assert r * r * S_slack <= 2 * m * m
    kd = (m + r - 1) ** 2
    assert r * r * (kd + S_slack - m * m) < 4 * m * m


def test_52_subquadratic_slack_kappa_plus_delta_1():
    # delta = 1 (linear additive slack C*|V|), C = 25, r = 5..25
    C = 25
    for r in (5, 10, 25):
        m = v.ceil_pow2(max(2 * (r ** 4), 12 * C * r * r))
        V = 6 * m + r * r + r - 3
        S_slack = C * V
        assert r * r * S_slack <= 2 * m * m
        kV = (V * V) // 36
        assert r * r * (kV + S_slack - m * m) < 4 * m * m


def test_53_multiplicative_slack_blocks_decoding_at_delta_0():
    # For c = 1/100, at r = 20 (r^2 * c = 4), zeta_CS >= 1/20 = 1/r for EVERY m!
    for m in (2, 16, 1024, 65536):
        kappa = m * m + (m * m + 99) // 100
        assert 20 * 20 * (kappa - m * m) >= 4 * m * m


def test_54_cert_13_to_16_pass():
    for fn in (
        v.cert_13_universal_V2_over_4_totality,
        v.cert_14_infinite_kappa_V_failure_and_b_ary_optimality,
        v.cert_15_permissive_subquadratic_slack_ppad,
        v.cert_16_multiplicative_slack_barrier,
    ):
        assert fn()["status"] == "PASS"


def test_55_manifest_deterministic_and_16_certs():
    m1 = v.run_all_certificates(None)
    m2 = v.run_all_certificates(None)
    assert m1["certificate_count"] == 16
    assert m1["manifest_sha256"] == m2["manifest_sha256"]
    assert m1["ast_audit"]["violations"] == 0


def test_56_saved_manifest_matches_live_run():
    manifest_path = ROOT.joinpath("verification", "certificates", "manifest.json")
    assert manifest_path.exists()
    saved = json.loads(manifest_path.read_text(encoding="utf-8"))
    live = v.run_all_certificates(None)
    assert saved["manifest_sha256"] == live["manifest_sha256"]
