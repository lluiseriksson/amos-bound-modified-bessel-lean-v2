"""Pytest suite for AST zero-float audit, exact symbolic identities, and 120-point rational certification."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_purity() -> None:
    violations = ast_zero_float_audit.audit_file(ROOT / "src" / "exact_verify.py")
    assert violations == [], f"Zero-float violations: {violations}"


def test_symbolic_identities() -> None:
    res = exact_verify.verify_symbolic_identities()
    assert len(res) == 8
    for key, val in res.items():
        assert val.startswith("verified_"), f"{key}: {val}"


def test_pythagorean_exact_points() -> None:
    # At n=1, x=2: B_1(2) = 1/2 exactly (since sqrt((3/2)^2 + 2^2) = 5/2)
    I1_lo, I1_hi = exact_verify.bessel_I_enclosure(1, Fraction(2, 1))
    I2_lo, I2_hi = exact_verify.bessel_I_enclosure(2, Fraction(2, 1))
    rho1_hi = I2_hi / I1_lo
    assert rho1_hi < Fraction(1, 2)

    # At n=2, x=4: L_2(4) = 1/2 exactly (since sqrt(3^2 + 4^2) = 5)
    I2_4_lo, I2_4_hi = exact_verify.bessel_I_enclosure(2, Fraction(4, 1))
    I3_4_lo, I3_4_hi = exact_verify.bessel_I_enclosure(3, Fraction(4, 1))
    rho2_lo = I3_4_lo / I2_4_hi
    assert rho2_lo > Fraction(1, 2)


def test_full_120_point_rational_grid() -> None:
    res = exact_verify.verify_rational_grid()
    assert res["grid_points"] == 120
    assert res["phi_points_certified"] == 108
    assert len(res["highlighted_rows"]) == 9
