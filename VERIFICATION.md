# Verification Record (`ARR-2026-3Q0VH7PMNV8C9VQE` v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Audit

- Toolchain: `leanprover/lean4:v4.36.0`
- Imports: `Init.Grind` only (zero Mathlib, zero external repositories)
- Compiler flag: `-DwarningAsError=true`
- Modules: `lean/PoincareWallsCore.lean`, `lean/PoincareWalls.lean`, `lean/AuditAxioms.lean`
- Audited theorems: **40**
- Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`

## 2. AST Zero-Float Exact Rational Python/SymPy Audit

- `python3 src/ast_zero_float_audit.py`: **0** float literals, calls, or `.evalf()` calls
- `python3 src/exact_verify.py`: **5/5** suites passed, regenerating `data/verification_certificates.json`
- `pytest -W error -v`: **6/6** tests passed with zero warnings

## 3. Manuscript & Hygiene Checks

- Zero occurrences of legacy archive identifiers (`grep -ic` = 0 across repository and extracted PDF text)
- Vector figures: `figures/fig1_poincare_dichotomy.pdf`, `figures/fig2_combes_thomas_decay.pdf`
- Stamped PDF passes `check_pdf_presentation.py` with 0 errors
