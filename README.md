# The Volume-Uniform Poincare Walls (AIRR.SCIENCE Record `ARR-2026-3Q0VH7PMNV8C9VQE` v2)

[![Verify Lean 4.36.0 and Zero-Float Exact Suite](https://github.com/lluiseriksson/poincare-walls-lattice-ym-v2/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/poincare-walls-lattice-ym-v2/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Ostersund, Sweden; `editor@airr.science`)  
**Canonical Record:** https://airr.science/papers/ARR-2026-3Q0VH7PMNV8C9VQE/

## Overview

This repository contains the completely self-contained Version 2 manuscript (`paper.pdf`, `paper.tex`), standalone zero-Mathlib Lean 4.36.0 formalization (`lean/`), and AST-audited zero-float exact rational Python/SymPy verification suite (`src/`, `tests/`, `data/`) establishing the exact two-sided scaling law for weighted block-Poincare inequalities on `su(N_c)`-valued 1-cochains over the `d`-dimensional periodic lattice torus `(Z/NZ)^d` (`N = L N'`):

1. **Exact Block-Map Reconciliation (`Q_avg` vs `Q_line`):** Proves sharp operator-norm bounds `||Q_avg A||^2 <= L^(2-d) ||A||^2` and `||Q_line A||^2 <= L ||A||^2`, plus an explicit counterexample (`||A||^2 = L`, `||Q_line A||^2 = L^2`) resolving the Version 1 normalization mismatch.
2. **Concrete `su(N_c)` & Discrete Bochner-Weitzenbock Identity:** Verifies the concrete Gell-Mann/Cartan orthonormal basis of `su(N_c)` (`dim_R = N_c^2 - 1`, unitary isometry, non-vacuity iff `N_c >= 2`) and `<A, K_0 A> = (1/2)||curl A||^2 + ||div A||^2 = E_Dir(A)`.
3. **Weight-Invariant Sharp Quadratic Kernel Walls (Wall 3A & Wall 3B) + Exact Fourier Closure:** Extends Wall 1 (`C_P >= L^(d-2)/w`) and Wall 2 (`C_P >= L/9` at `w=1, d>=3`) with explicit algebraic modes in `Fluct cap ker Q_avg cap ker Q_line` forcing `C_P >= L(L+2)/48` (all `L=2M>=4, N'>=1, w>=0`) and `C_P >= L(L+1)/12` (all `L>=2`, even `N'`, `w>=0`), plus exact Fourier closure `C_P^* = max(L^(d-2)/w, (4 sin^2(pi/(2L)))^{-1})`.
4. **Constructive Dimension-Free Block-Neumann Upper Bound & Exact Closure at `L = 2, 3`:** Proves `||A||^2 <= ((L^2 - (L mod 2))/8) <A, K_0 A> + L^(d-2) ||Q_avg A||^2` uniformly in all `d, L, N' >= 1`, closing `C_P^* = 1/2` at `L = 2` (`w >= 2^(d-1)` or on `ker Q_avg`, and `1` at `w = 2^(d-2)` via Wall 1) and `C_P^* = 1` at `L = 3` (`w >= 3^(d-2)`).
5. **Self-Contained Ordered-Field Combes-Thomas Decay Engine:** Explicit gauge-fixed covariance `K_{L,w,a} = K_0 + a w Q_avg^dagger Q_avg` with exact `ell^infty`-range `R = max(1, L-1)`, off-diagonal row-sum bound `B_off = 2d + a` at Balaban weight `w = L^(d-2)`, and `N'`-uniform rational exponential tilt base `lambda = (1 - delta)^{-1} > 1`.

## Quick Verification

```bash
cd lean
lean -DwarningAsError=true -o PoincareWallsCore.olean PoincareWallsCore.lean
LEAN_PATH=. lean -DwarningAsError=true -o PoincareWalls.olean PoincareWalls.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -W error -v
```
