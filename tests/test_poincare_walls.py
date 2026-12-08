"""Zero-float pytest suite for ARR-2026-3Q0VH7PMNV8C9VQE (v2)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_su_n_adjoint_model() -> None:
    res = exact_verify.verify_su_n_model()
    assert res["su(2)"]["dim_R"] == 3
    assert res["su(3)"]["dim_R"] == 8
    assert res["su(4)"]["dim_R"] == 15


def test_bochner_weitzenbock_and_v1_qline_counterexample() -> None:
    res = exact_verify.verify_bochner_and_block_maps()
    assert res["bochner_weitzenbock_d3_N4"]["exact_match"] is True
    assert res["v1_qline_counterexample_d3_L2_Np2"]["violates_inv_L_contraction"] is True


def test_three_walls_exact_rational() -> None:
    res = exact_verify.verify_all_three_walls_exact()
    assert len(res["wall2_square_wave"]) >= 4
    assert len(res["wall3a_triangle_wave"]) >= 4
    assert len(res["wall3b_antiperiodic_ramp"]) >= 4
    assert all(r["in_ker_qAvg_and_ker_qLine"] for r in res["wall3a_triangle_wave"])


def test_exact_fourier_spectral_closure() -> None:
    res = exact_verify.verify_exact_fourier_spectral_closure()
    assert len(res["fourier_spectral_closure"]) == 5


def test_combes_thomas_Nprime_uniform_and_direct_solve() -> None:
    res = exact_verify.verify_combes_thomas_certificates()
    assert all(r["budget_satisfied"] for r in res["Nprime_uniform_ct_table"])
    assert all(r["tilted_sq_le_amp_sq"] for r in res["direct_exact_inverse_check_d1_L2_N8"])
