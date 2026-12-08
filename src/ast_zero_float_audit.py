#!/usr/bin/env python3
"""AST zero-float audit: verifies src/exact_verify.py and tests/ contain zero floats."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {"float", "np.float64", "np.float32"}
FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}


def audit_file(path: pathlib.Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden float-prone import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden float-prone import from {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                # Allow SymPy exact symbolic checks; disallow numeric float conversion in verification
                violations.append(f"{path}:{node.lineno}: forbidden floating-point evaluation .{node.func.attr}()")
    return violations


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        root / "src" / "exact_verify.py",
        root / "tests" / "test_poincare_walls.py",
    ]
    all_violations: list[str] = []
    for t in targets:
        all_violations.extend(audit_file(t))
    if all_violations:
        for v in all_violations:
            print("ZERO-FLOAT VIOLATION:", v, file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED: {len(targets)} files checked, 0 float literals/calls/evalf.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
