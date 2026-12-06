"""AST auditor enforcing strict zero-float purity on exact verification modules."""
from __future__ import annotations

import ast
from pathlib import Path

FORBIDDEN_MODULES = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "mpmath",
    "decimal",
    "statistics",
    "random",
}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}
FORBIDDEN_ATTRS = {"evalf", "n", "as_float", "float64", "float32"}


def audit_file(path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(
                f"{path.name}:{node.lineno}: forbidden float/complex literal {node.value!r}"
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    violations.append(
                        f"{path.name}:{node.lineno}: forbidden import '{alias.name}'"
                    )
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_MODULES:
                violations.append(
                    f"{path.name}:{node.lineno}: forbidden from-import '{node.module}'"
                )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(
                    f"{path.name}:{node.lineno}: forbidden call '{node.func.id}(...)'"
                )
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_ATTRS:
                violations.append(
                    f"{path.name}:{node.lineno}: forbidden attribute call '.{node.func.attr}(...)'"
                )
    return violations


def main() -> None:
    root = Path(__file__).resolve().parent
    targets = [root / "exact_verify.py"]
    all_violations: list[str] = []
    for target in targets:
        all_violations.extend(audit_file(target))
    if all_violations:
        raise SystemExit("AST zero-float audit FAILED:\n" + "\n".join(all_violations))
    print(f"AST zero-float audit PASSED ({len(targets)} file(s), 0 violations).")


if __name__ == "__main__":
    main()
