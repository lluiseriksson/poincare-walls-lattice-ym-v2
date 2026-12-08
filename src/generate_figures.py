#!/usr/bin/env python3
"""Generate 2 publication-grade vector PDF figures for ARR-2026-3Q0VH7PMNV8C9VQE (v2)."""
from __future__ import annotations

import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})

REPO = pathlib.Path("/srv/work/pc-main/legacy-upgrade/work_3Q0VH7PM/repo")
FIG_DIR = REPO / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1() -> None:
    """Figure 1: Two-sided sharp scaling envelope of optimal block-Poincare constant C_P^*(d, L, N'; w)."""
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    Ls_all = np.arange(2, 25)
    Ls_even = np.arange(4, 25, 2)

    # Exact spectral optimal & algebraic bounds (independent of d when w = L^(d-2))
    c_upper = (Ls_all ** 2 - (Ls_all % 2)) / 8.0
    c_neu_exact = 1.0 / (4.0 * np.sin(np.pi / (2.0 * Ls_all)) ** 2)
    c_ramp = Ls_all * (Ls_all + 1.0) / 12.0
    c_tri = Ls_even * (Ls_even + 2.0) / 48.0
    c_fourier_per = 1.0 / (4.0 * np.sin(np.pi / Ls_all) ** 2)
    c_wall2 = Ls_even / 9.0

    # Panel (a): d = 3, unweighted w = 1 vs Balaban weight w = L^(d-2)
    ax = axes[0]
    ax.plot(Ls_all, c_upper, "k-", lw=2.0, label=r"Upper bound $(L^2 - (L\,\mathrm{mod}\,2))/8$ (Lean 4)")
    ax.plot(Ls_all, c_neu_exact, "b-", lw=1.7, label=r"$\ker Q_{\mathrm{avg}}$ / $w\geq 2^{d-1}$ exact $(4\sin^2(\pi/2L))^{-1}$ (even $N'$)")
    ax.plot(Ls_all, c_ramp, "g--", lw=1.6, label=r"Wall 3B ramp $L(L+1)/12$ (Lean 4, $\forall w$)")
    ax.plot(Ls_even, c_tri, "m-.", lw=1.5, label=r"Wall 3A tri $L(L+2)/48$ (Lean 4, $\forall N',w$)")
    ax.plot(Ls_all, Ls_all, color="#d95f02", ls=":", lw=1.7, label=r"Wall 1 const $L^{d-2} = L$ ($w=1$ only)")
    ax.plot(Ls_even, c_wall2, color="#7570b3", ls=":", lw=1.5, label=r"v1 Wall 2 sq-wave $L/9$ ($w=1$)")
    ax.fill_between(Ls_all, c_ramp, c_upper, color="#a6dba0", alpha=0.22, label=r"1.5$\times$ $\ker Q_{\mathrm{avg}}$ pinch (exact at $L=2,3$)")
    ax.set_yscale("log")
    ax.set_xlabel(r"Block scale $L$")
    ax.set_ylabel(r"Poincaré constant $C_P$")
    ax.set_title(r"(a) $d = 3$: Kernel $\Theta(L^2)$ dominates Wall 1 ($L$) & v1 Wall 2 ($L/9$)")
    ax.set_xlim(2, 24)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, ncol=1)

    # Panel (b): d = 4 & d = 5 showing Balaban rescaling w = L^(d-2) eliminates Wall 1 but NOT Wall 3
    ax = axes[1]
    ax.plot(Ls_all, np.maximum(Ls_all ** 3, c_upper), color="#e41a1c", ls="-", lw=1.9,
            label=r"$d=5$, unweighted ($w=1$): $\max(L^3, L^2/8)$")
    ax.plot(Ls_all, np.maximum(Ls_all ** 2, c_upper), color="#ff7f00", ls="--", lw=1.8,
            label=r"$d=4$, unweighted ($w=1$): $C_P^* \geq L^2$")
    ax.plot(Ls_all, np.maximum(1.0, c_upper), "k-", lw=2.0,
            label=r"Balaban weight $w = L^{d-2}$ ($\forall d$): $\max(1, (L^2{-}(L\,\mathrm{mod}\,2))/8)$")
    ax.plot(Ls_all, np.maximum(1.0, c_neu_exact), "b-", lw=1.6,
            label=r"Balaban exact $C_P^* = \max(1, (4\sin^2(\pi/2L))^{-1})$")
    ax.plot(Ls_all, c_fourier_per, color="#4daf4a", ls="-.", lw=1.4,
            label=r"Period-$L$ Fourier $(4\sin^2(\pi/L))^{-1}$ ($\forall N', w$)")
    ax.plot(Ls_all, c_ramp, "g--", lw=1.3, alpha=0.85, label=r"Wall 3B ramp $L(L+1)/12$ ($\forall d, w$)")
    ax.set_yscale("log")
    ax.set_xlabel(r"Block scale $L$")
    ax.set_ylabel(r"Poincaré constant $C_P$")
    ax.set_title(r"(b) Weight $w=L^{d-2}$ removes $L^{d-2}$ wall; $\Theta(L^2)$ kernel wall persists")
    ax.set_xlim(2, 24)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, ncol=1)

    fig.tight_layout()
    out = FIG_DIR / "fig1_poincare_dichotomy.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2() -> None:
    """Figure 2: Thermodynamic N'-uniform Combes-Thomas decay at fixed L vs L->infinity collapse."""
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel (a): Certified N'-uniform decay rate theta(d=4, L, a=1, w=L^2) vs exact optimal log(1+beta)/R
    ax = axes[0]
    Ls = np.arange(2, 17)
    d = 4
    a = 1.0
    theta_rat = []
    theta_opt = []
    theta_unw = []
    for L in Ls:
        c_up_bal = max(1.0, (L * L - (L % 2)) / 8.0)
        c_bal = min(1.0, a) / c_up_bal
        R = max(1, L - 1)
        B_bal = 2.0 * d + a
        beta_bal = c_bal / (2.0 * B_bal)
        delta_bal = beta_bal / (R * (1.0 + beta_bal))
        lam_bal = 1.0 / (1.0 - delta_bal)
        theta_rat.append(math.log(lam_bal))
        theta_opt.append(math.log(1.0 + beta_bal) / R)

        # Unweighted w = 1 in d = 4: C_up = max(L^2, L^2/8) = L^2, B_off = 2d + a L^{-2}
        c_unw = min(1.0, a) / float(L * L)
        B_unw = 2.0 * d + a / float(L * L)
        beta_unw = c_unw / (2.0 * B_unw)
        theta_unw.append(math.log(1.0 + beta_unw) / R)

    ax.plot(Ls, theta_opt, "b-", lw=1.9, label=r"Optimal CT rate $\frac{1}{R}\ln(1+\beta)$ ($w=L^{d-2}$)")
    ax.plot(Ls, theta_rat, "ro--", ms=3.8, lw=1.4, label=r"Lean 4 rational rate $\ln\lambda_{\mathrm{rat}}$ ($w=L^{d-2}$)")
    ax.plot(Ls, theta_unw, "k:", lw=1.8, label=r"Unweighted rate ($w=1$, $d=4$): $c=L^{-2}$")
    ax.set_yscale("log")
    ax.set_xlabel(r"Block scale $L$ (arbitrary coarse side $N' \geq 1$)")
    ax.set_ylabel(r"Exponential decay rate $\theta(4, L, a=1)$")
    ax.set_title(r"(a) $N'$-uniform CT rate ($d=4, a=1$): $O(L^{-3})$ collapse", fontsize=9.8)
    ax.set_xlim(2, 16)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Certified kernel envelope (2/c) * lambda^{-r} vs distance r for fixed L = 2, 3, 4 (uniform in N'!)
    ax = axes[1]
    rs = np.arange(0, 61)
    colors = {2: "#1b9e77", 3: "#d95f02", 4: "#7570b3"}
    for L in (2, 3, 4):
        c_up_bal = max(1.0, (L * L - (L % 2)) / 8.0)
        c_bal = 1.0 / c_up_bal
        R = max(1, L - 1)
        B_bal = 2.0 * d + 1.0
        beta_bal = c_bal / (2.0 * B_bal)
        delta_bal = beta_bal / (R * (1.0 + beta_bal))
        lam_bal = 1.0 / (1.0 - delta_bal)
        env = (2.0 / c_bal) * (lam_bal ** (-rs))
        ax.plot(rs, env, color=colors[L], lw=1.9,
                label=rf"$L={L}$ ($\forall N' \geq 1$): $c={c_bal:.2f}$, $\lambda={lam_bal:.4f}$")
    ax.set_yscale("log")
    ax.set_xlabel(r"Torus $\ell^\infty$ bond pseudometric $r = \mathrm{dist}_\infty(q, p_0)$")
    ax.set_ylabel(r"Kernel bound $\|(K_{L,w,a}^{-1})_{q,p_0}\|_{\mathrm{op}} \leq (2/c)\lambda^{-r}$")
    ax.set_title(r"(b) $N'$-uniform decay envelopes ($d=4, a=1, w=L^2$)", fontsize=9.8)
    ax.set_xlim(0, 60)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.4)
    out = FIG_DIR / "fig2_combes_thomas_decay.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
