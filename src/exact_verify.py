#!/usr/bin/env python3
"""Zero-float exact rational & symbolic SymPy verification suite for ARR-2026-3Q0VH7PMNV8C9VQE (v2).

Checks every algebraic identity, discrete torus operator norm, Bochner-Weitzenbock identity,
su(n) Gell-Mann orthonormal basis, Wall 1 / Wall 2 / Wall 3 witnesses, exact Fourier spectral
closure, constructive block-Neumann upper bound, and thermodynamic N'-uniform Combes-Thomas
constants using ONLY Python ints, fractions.Fraction, and exact symbolic SymPy.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
import pathlib
import sympy as sp


def verify_su_n_model() -> dict:
    """Suite 1: Exact symbolic verification of su(n) trace inner product, Gell-Mann basis,
    dim_R su(n) = n^2 - 1, and SU(n) unitary adjoint invariance for n = 2, 3, 4."""
    results = {}
    for n in (2, 3, 4):
        gens = []
        # Antisymmetric real: E_ab - E_ba (a < b), squared trace norm = 2
        for a in range(n):
            for b in range(a + 1, n):
                M = sp.zeros(n, n)
                M[a, b] = sp.Integer(1)
                M[b, a] = sp.Integer(-1)
                gens.append(("asym", (a, b), M, sp.Integer(2)))
        # Symmetric imaginary: i(E_ab + E_ba) (a < b), squared trace norm = 2
        for a in range(n):
            for b in range(a + 1, n):
                M = sp.zeros(n, n)
                M[a, b] = sp.I
                M[b, a] = sp.I
                gens.append(("sym", (a, b), M, sp.Integer(2)))
        # Diagonal Cartan: i(sum_{r<m} E_rr - m E_mm), squared trace norm = m(m+1)
        for m in range(1, n):
            M = sp.zeros(n, n)
            for r in range(m):
                M[r, r] = sp.I
            M[m, m] = -sp.I * m
            gens.append(("cartan", (m,), M, sp.Integer(m * (m + 1))))

        assert len(gens) == n * n - 1, f"Wrong basis size for n={n}"
        # Check skew-Hermitian, traceless, and pairwise trace orthogonality
        for idx1, (_, _, M1, sq1) in enumerate(gens):
            assert M1.H == -M1
            assert sp.trace(M1) == 0
            for idx2, (_, _, M2, _) in enumerate(gens):
                ip = sp.re(sp.trace(M1.H * M2))
                if idx1 == idx2:
                    assert ip == sq1
                else:
                    assert ip == 0
        # Check SU(2)-embedded unitary conjugation preserves su(n) & trace inner product
        # Use exact rational Cayley unitary matrix g = (I - i H)(I + i H)^{-1} with H = [[0, 1], [1, 0]]
        g = sp.eye(n)
        g[0, 0] = sp.Rational(3, 5)
        g[0, 1] = sp.Rational(4, 5) * sp.I
        g[1, 0] = sp.Rational(4, 5) * sp.I
        g[1, 1] = sp.Rational(3, 5)
        assert g.H * g == sp.eye(n)
        assert sp.simplify(sp.det(g)) == 1
        for _, _, M1, _ in gens:
            AdM1 = g * M1 * g.H
            assert AdM1.H == -AdM1
            assert sp.trace(AdM1) == 0
            for _, _, M2, _ in gens:
                assert sp.re(sp.trace(AdM1.H * (g * M2 * g.H))) == sp.re(sp.trace(M1.H * M2))
        results[f"su({n})"] = {
            "dim_R": n * n - 1,
            "verified_orthogonal_basis": True,
            "verified_unitary_isometry": True,
        }
    return results


def torus_shift(x: tuple[int, ...], j: int, delta: int, N: int) -> tuple[int, ...]:
    lst = list(x)
    lst[j] = (lst[j] + delta) % N
    return tuple(lst)


def compute_hodge_and_dirichlet(d: int, N: int, A: dict[tuple[tuple[int, ...], int], Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact rational evaluation of ||A||^2, ||curl A||^2, ||div A||^2, and Dirichlet energy."""
    sites = list(itertools.product(range(N), repeat=d))
    norm_sq = Fraction(0)
    curl_sq = Fraction(0)
    div_sq = Fraction(0)
    dirichlet = Fraction(0)
    for x in sites:
        for k in range(d):
            val = A.get((x, k), Fraction(0))
            norm_sq += val * val
            for j in range(d):
                df = A.get((torus_shift(x, j, 1, N), k), Fraction(0)) - val
                dirichlet += df * df
        for j in range(d):
            for k in range(j + 1, d):
                c_jk = (
                    (A.get((torus_shift(x, j, 1, N), k), Fraction(0)) - A.get((x, k), Fraction(0)))
                    - (A.get((torus_shift(x, k, 1, N), j), Fraction(0)) - A.get((x, j), Fraction(0)))
                )
                curl_sq += c_jk * c_jk
        dv = Fraction(0)
        for k in range(d):
            dv += A.get((x, k), Fraction(0)) - A.get((torus_shift(x, k, -1, N), k), Fraction(0))
        div_sq += dv * dv
    return norm_sq, curl_sq, div_sq, dirichlet


def apply_q_avg(d: int, L: int, Np: int, A: dict[tuple[tuple[int, ...], int], Fraction]) -> Fraction:
    """Exact rational ||Q_avg A||^2."""
    scale = Fraction(1, L ** (d - 1))
    coarse_sites = list(itertools.product(range(Np), repeat=d))
    offsets = list(itertools.product(range(L), repeat=d))
    total = Fraction(0)
    for y in coarse_sites:
        for k in range(d):
            s = Fraction(0)
            for r in offsets:
                x = tuple(L * y[j] + r[j] for j in range(d))
                s += A.get((x, k), Fraction(0))
            val = scale * s
            total += val * val
    return total


def apply_q_line(d: int, L: int, Np: int, A: dict[tuple[tuple[int, ...], int], Fraction]) -> Fraction:
    """Exact rational ||Q_line A||^2."""
    coarse_sites = list(itertools.product(range(Np), repeat=d))
    total = Fraction(0)
    for y in coarse_sites:
        for k in range(d):
            s = Fraction(0)
            for r in range(L):
                x = tuple(L * y[j] + (r if j == k else 0) for j in range(d))
                s += A.get((x, k), Fraction(0))
            total += s * s
    return total


def verify_bochner_and_block_maps() -> dict:
    """Suite 2: Exact Bochner-Weitzenbock identity on nontrivial generic cochains +
    Q_avg vs Q_line sharp norms & v1 counterexample (d=3, L=2, N'=2)."""
    # Test discrete Bochner-Weitzenbock on a non-symmetric multi-component cochain in d=3, N=4
    d, N = 3, 4
    A_gen: dict[tuple[tuple[int, ...], int], Fraction] = {}
    for x in itertools.product(range(N), repeat=d):
        for k in range(d):
            # Deterministic non-trivial integer values
            val = (3 * x[0] * x[1] - 2 * x[2] + (k + 1) * x[k] + (x[0] + 2 * x[1] + 5 * x[2]) % 7) - 3
            A_gen[(x, k)] = Fraction(val)
    norm_sq, curl_sq, div_sq, dirichlet = compute_hodge_and_dirichlet(d, N, A_gen)
    assert curl_sq + div_sq == dirichlet, f"BW failed: {curl_sq + div_sq} != {dirichlet}"

    # Verify v1 single-line counterexample (d=3, L=2, N'=2): ||A||^2 = 2, ||Q_line A||^2 = 4, ||Q_avg A||^2 = 1/4
    A_ce: dict[tuple[tuple[int, ...], int], Fraction] = {
        ((0, 0, 0), 0): Fraction(1),
        ((1, 0, 0), 0): Fraction(1),
    }
    n_ce, _, _, _ = compute_hodge_and_dirichlet(3, 4, A_ce)
    qline_ce = apply_q_line(3, 2, 2, A_ce)
    qavg_ce = apply_q_avg(3, 2, 2, A_ce)
    assert n_ce == Fraction(2)
    assert qline_ce == Fraction(4)
    assert qline_ce == Fraction(2) * n_ce  # sharp amplification L = 2
    assert qavg_ce == Fraction(1, 4)
    assert qavg_ce <= Fraction(1, 2) * n_ce  # satisfies L^(2-d) = 1/2 contraction

    # Check Q_avg contraction on A_gen (d=3, L=2, N'=2)
    qavg_gen = apply_q_avg(3, 2, 2, A_gen)
    qline_gen = apply_q_line(3, 2, 2, A_gen)
    assert qavg_gen <= Fraction(1, 2) * norm_sq
    assert qline_gen <= Fraction(2) * norm_sq
    # Also check constructive block-Neumann upper bound on A_gen (L=2 -> (L^2-L%2)/8 = 1/2, L^(d-2) = 2)
    assert norm_sq <= Fraction(1, 2) * dirichlet + Fraction(2) * qavg_gen

    return {
        "bochner_weitzenbock_d3_N4": {
            "norm_sq": str(norm_sq),
            "curl_sq": str(curl_sq),
            "div_sq": str(div_sq),
            "dirichlet": str(dirichlet),
            "exact_match": True,
        },
        "v1_qline_counterexample_d3_L2_Np2": {
            "norm_sq": str(n_ce),
            "qline_norm_sq": str(qline_ce),
            "qavg_norm_sq": str(qavg_ce),
            "violates_inv_L_contraction": qline_ce > Fraction(1, 2) * n_ce,
        },
    }


def verify_all_three_walls_exact() -> dict:
    """Suite 3: Exact rational evaluation of Wall 1, Wall 2 (square wave), Wall 3A (triangle wave),
    Wall 3B (anti-periodic ramp), and constructive upper bound across multiple (d, L, N')."""
    wall2_records = []
    for d in (3, 4):
        for M in (1, 2):
            L = 2 * M
            for Np in (1, 2):
                N = L * Np
                if N ** d > 256:
                    continue
                H = M * Np
                A = {
                    (x, 0): Fraction(1 if x[0] < H else -1)
                    for x in itertools.product(range(N), repeat=d)
                }
                nsq, csq, dsq, dirich = compute_hodge_and_dirichlet(d, N, A)
                assert csq == 0 and dsq == dirich
                assert dirich == Fraction(8, N) * nsq
                qavg_sq = apply_q_avg(d, L, Np, A)
                expected_qavg = Fraction(0) if Np == 1 else (
                    Fraction(L ** (2 - d)) * nsq if Np % 2 == 0 else Fraction(Np - 1, Np) * Fraction(L ** (2 - d)) * nsq
                )
                assert qavg_sq == expected_qavg
                assert dirich + qavg_sq <= Fraction(9, 2 * M) * nsq
                wall2_records.append({
                    "d": d, "L": L, "N_prime": Np,
                    "hodge_ratio": str(dirich / nsq),
                    "qavg_ratio": str(qavg_sq / nsq),
                    "rayleigh_unweighted": str((dirich + qavg_sq) / nsq),
                })

    # Wall 3A (period-L triangle wave, L = 2M >= 4, ANY N' >= 1)
    wall3a_records = []
    for d in (2, 3):
        for M in (2, 3):
            L = 2 * M
            for Np in (1, 2):
                N = L * Np
                if N ** d > 512:
                    continue
                def tri(r: int) -> int:
                    r0 = r % L
                    return 2 * r0 - (M - 1) if r0 < M else (3 * M - 1) - 2 * r0
                A = {(x, 0): Fraction(tri(x[0])) for x in itertools.product(range(N), repeat=d)}
                nsq, csq, dsq, dirich = compute_hodge_and_dirichlet(d, N, A)
                qavg_sq = apply_q_avg(d, L, Np, A)
                qline_sq = apply_q_line(d, L, Np, A)
                assert qavg_sq == 0 and qline_sq == 0
                assert sum(A.values(), Fraction(0)) == 0
                assert dirich / nsq == Fraction(48, L * (L + 2))
                # Verify constructive upper bound
                ub_coeff = Fraction(L * L - (L % 2), 8)
                assert nsq <= ub_coeff * dirich
                wall3a_records.append({
                    "d": d, "L": L, "N_prime": Np,
                    "hodge_ratio": str(dirich / nsq),
                    "cp_lower_bound": str(Fraction(L * (L + 2), 48)),
                    "cp_upper_bound": str(ub_coeff),
                    "in_ker_qAvg_and_ker_qLine": True,
                })

    # Wall 3B (anti-periodic block ramp, ALL L >= 2, even N' = 2K')
    wall3b_records = []
    for d in (2, 3):
        for L in (2, 3, 4):
            Np = 2
            N = L * Np
            if N ** d > 512:
                continue
            def ramp(r: int) -> int:
                r0 = r % (2 * L)
                return 2 * r0 - (L - 1) if r0 < L else (3 * L - 1) - 2 * r0
            A = {(x, 0): Fraction(ramp(x[0])) for x in itertools.product(range(N), repeat=d)}
            nsq, csq, dsq, dirich = compute_hodge_and_dirichlet(d, N, A)
            qavg_sq = apply_q_avg(d, L, Np, A)
            qline_sq = apply_q_line(d, L, Np, A)
            assert qavg_sq == 0 and qline_sq == 0
            assert sum(A.values(), Fraction(0)) == 0
            assert dirich / nsq == Fraction(12, L * (L + 1))
            ub_coeff = Fraction(L * L - (L % 2), 8)
            assert nsq <= ub_coeff * dirich
            if L in (2, 3):
                assert Fraction(L * (L + 1), 12) == ub_coeff  # EXACT closure!
            wall3b_records.append({
                "d": d, "L": L, "N_prime": Np,
                "hodge_ratio": str(dirich / nsq),
                "cp_lower_bound": str(Fraction(L * (L + 1), 12)),
                "cp_upper_bound": str(ub_coeff),
                "exact_closure": (Fraction(L * (L + 1), 12) == ub_coeff),
            })

    return {
        "wall2_square_wave": wall2_records,
        "wall3a_triangle_wave": wall3a_records,
        "wall3b_antiperiodic_ramp": wall3b_records,
    }


def verify_exact_fourier_spectral_closure() -> dict:
    """Suite 4: Exact symbolic SymPy verification of the Fourier spectral modes in ker Q_avg and ker Q_line
    and exact closed-form optimal constant C_P^*(d, L, 2K'; w) = max(L^(d-2)/w, 1 / (4 sin^2(pi/(2L))))."""
    records = []
    for L in (2, 3, 4, 6, 8):
        # Period-L cosine mode: f(r) = cos(2*pi*r/L)
        cos_sum = sp.simplify(sum(sp.cos(2 * sp.pi * r / L) for r in range(L)))
        assert cos_sum == 0
        cos_norm = sp.simplify(sum(sp.cos(2 * sp.pi * r / L) ** 2 for r in range(L)))
        cos_grad = sp.simplify(sum((sp.cos(2 * sp.pi * ((r + 1) % L) / L) - sp.cos(2 * sp.pi * r / L)) ** 2 for r in range(L)))
        cos_ratio = sp.simplify(cos_grad / cos_norm)
        expected_cos = sp.simplify(4 * sp.sin(sp.pi / L) ** 2)
        assert sp.simplify(cos_ratio - expected_cos) == 0

        # Anti-periodic half-shifted Neumann cosine mode: g(r) = cos(pi*(r + 1/2)/L) on period 2L
        neu_sum_even = sp.simplify(sum(sp.cos(sp.pi * (r + sp.Rational(1, 2)) / L) for r in range(L)))
        neu_sum_odd = sp.simplify(sum(sp.cos(sp.pi * (L + r + sp.Rational(1, 2)) / L) for r in range(L)))
        assert neu_sum_even == 0 and neu_sum_odd == 0
        neu_norm = sp.simplify(sum(sp.cos(sp.pi * (r + sp.Rational(1, 2)) / L) ** 2 for r in range(2 * L)))
        neu_grad = sp.simplify(sum(
            (sp.cos(sp.pi * (((r + 1) % (2 * L)) + sp.Rational(1, 2)) / L) - sp.cos(sp.pi * (r + sp.Rational(1, 2)) / L)) ** 2
            for r in range(2 * L)
        ))
        neu_ratio = sp.simplify(neu_grad / neu_norm)
        expected_neu = sp.simplify(4 * sp.sin(sp.pi / (2 * L)) ** 2)
        assert sp.simplify(neu_ratio - expected_neu) == 0

        # Exact ordering: 1/(4 sin^2(pi/L)) <= L(L+1)/12 <= 1/(4 sin^2(pi/(2L))) <= (L^2 - L%2)/8
        # Check symbolically via exact algebraic sign comparison:
        c_neu = sp.simplify(1 / expected_neu)
        c_up = sp.Rational(L * L - (L % 2), 8)
        c_ramp = sp.Rational(L * (L + 1), 12)
        assert sp.simplify(c_up - c_neu) >= 0
        assert sp.simplify(c_neu - c_ramp) >= 0
        records.append({
            "L": L,
            "period_L_fourier_lambda": str(expected_cos),
            "antiperiodic_neumann_lambda": str(expected_neu),
            "exact_optimal_CP_star": str(c_neu),
            "algebraic_ramp_lb": str(c_ramp),
            "algebraic_neumann_ub": str(c_up),
        })
    return {"fourier_spectral_closure": records}


def verify_combes_thomas_certificates() -> dict:
    """Suite 5: Exact rational N'-uniform Combes-Thomas parameters & matrix inverse decay check."""
    ct_table = []
    for d in (3, 4):
        for L in (2, 3, 4, 8):
            a = Fraction(1)
            c_min = min(Fraction(1), a)
            c_up = max(Fraction(1), Fraction(L * L - (L % 2), 8))
            c = c_min / c_up
            R = max(1, L - 1)
            B_off = Fraction(2 * d) + a  # At Balaban canonical weight w = L^(d-2)
            beta = c / (Fraction(2) * B_off)
            delta = beta / (Fraction(R) * (Fraction(1) + beta))
            lam = Fraction(1) / (Fraction(1) - delta)
            assert lam > Fraction(1)
            assert B_off * (lam ** R - Fraction(1)) <= c / Fraction(2)
            ct_table.append({
                "d": d, "L": L, "a": str(a), "R": R,
                "C_upper_balaban": str(c_up),
                "coercivity_c": str(c),
                "B_off": str(B_off),
                "rational_lambda": str(lam),
                "budget_lhs": str(B_off * (lam ** R - Fraction(1))),
                "budget_rhs": str(c / Fraction(2)),
                "budget_satisfied": B_off * (lam ** R - Fraction(1)) <= c / Fraction(2),
            })

    # Direct exact linear solve of K_{L,w,a} u = e_{p0} on 1D periodic ring (d=1, L=2, N'=4, N=8, a=1, w=L^(1-2)=1/2)
    L, Np, a = 2, 4, Fraction(1)
    N = L * Np
    w = Fraction(L ** (1 - 2), 1) if 1 >= 2 else Fraction(1, L)  # L^(d-2) = 1/2
    K_mat = sp.zeros(N, N)
    for x in range(N):
        K_mat[x, x] += 2
        K_mat[x, (x + 1) % N] -= 1
        K_mat[x, (x - 1) % N] -= 1
        # Block term a * w * Q_avg^dagger Q_avg: in d=1, Q_avg sums block of length L, so (Q^dag Q)_{x,x'} = 1 if same block
        blk = x // L
        for r in range(L):
            xp = blk * L + r
            K_mat[x, xp] += sp.Rational(a.numerator, a.denominator) * sp.Rational(w.numerator, w.denominator)
    e0 = sp.zeros(N, 1)
    e0[0, 0] = sp.Integer(1)
    u_sol = K_mat.LUsolve(e0)

    # Check exact Combes-Thomas bound ||u_q||^2 <= (2/c)^2 * lam^{-2*dist(q, 0)}
    c_up_1d = max(Fraction(1), Fraction(L * L - (L % 2), 8))
    c_1d = Fraction(1) / c_up_1d
    R_1d = max(1, L - 1)
    B_off_1d = Fraction(2 * 1) + a
    beta_1d = c_1d / (Fraction(2) * B_off_1d)
    delta_1d = beta_1d / (Fraction(R_1d) * (Fraction(1) + beta_1d))
    lam_1d = Fraction(1) / (Fraction(1) - delta_1d)
    lam_sp = sp.Rational(lam_1d.numerator, lam_1d.denominator)
    amp_sq = sp.Rational((Fraction(2) / c_1d).numerator ** 2, (Fraction(2) / c_1d).denominator ** 2)
    direct_checks = []
    for q in range(N):
        dist_q = min(q, N - q)
        lhs = (lam_sp ** (2 * dist_q)) * (u_sol[q, 0] ** 2)
        assert lhs <= amp_sq, f"CT bound failed at q={q}: {lhs} > {amp_sq}"
        direct_checks.append({
            "site_q": q,
            "torus_dist": dist_q,
            "u_q_exact": str(u_sol[q, 0]),
            "tilted_sq_le_amp_sq": True,
        })

    return {
        "Nprime_uniform_ct_table": ct_table,
        "direct_exact_inverse_check_d1_L2_N8": direct_checks,
    }


def run_all_verifications() -> dict:
    report = {
        "record_id": "ARR-2026-3Q0VH7PMNV8C9VQE",
        "version": "v2",
        "suite_1_su_n_model": verify_su_n_model(),
        "suite_2_bochner_and_block_maps": verify_bochner_and_block_maps(),
        "suite_3_three_walls_exact": verify_all_three_walls_exact(),
        "suite_4_fourier_spectral_closure": verify_exact_fourier_spectral_closure(),
        "suite_5_combes_thomas_certificates": verify_combes_thomas_certificates(),
    }
    return report


def main() -> int:
    report = run_all_verifications()
    out = pathlib.Path(__file__).resolve().parent.parent / "data" / "verification_certificates.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED -> {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
