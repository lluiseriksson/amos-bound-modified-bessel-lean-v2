"""Zero-float exact symbolic (SymPy) and certified rational-interval verifier
for the two-sided Amos bounds, dual psi-barrier, and unconditional consumer theorems.

AST-audited: contains ZERO floating-point literals, calls, or numeric libraries.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sympy as sp


def _fact(k: int) -> int:
    res = 1
    for i in range(2, k + 1):
        res *= i
    return res


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return _fact(n) // (_fact(k) * _fact(n - k))


def _frac_to_decimal_str(val: Fraction, digits: int = 12) -> str:
    """Format an exact Fraction to a fixed decimal string using integer arithmetic only."""
    neg = val < 0
    v = -val if neg else val
    scale = 10 ** digits
    scaled = (v.numerator * scale + v.denominator // 2) // v.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def verify_symbolic_identities() -> dict[str, str]:
    """Verify all algebraic and differential identities symbolically in exact SymPy."""
    x, n, m = sp.symbols("x n m", positive=True)
    r, s, a, B, L = sp.symbols("r s a B L", positive=True)
    I0, I1, I2 = sp.symbols("I0 I1 I2", positive=True)
    R0, R1, R2 = sp.symbols("R0 R1 R2", positive=True)

    # 1. Riccati ODE from I_n' = I_{n+1} + (n/x) I_n and I_{n+1}' = I_n - ((n+1)/x) I_{n+1}
    I0_p = I1 + (n / x) * I0
    I1_p = I0 - ((n + 1) / x) * I1
    rho = I1 / I0
    rho_p = sp.simplify((I1_p * I0 - I1 * I0_p) / I0**2)
    Q_rho = 1 - ((2 * n + 1) / x) * rho - rho**2
    assert sp.simplify(rho_p - Q_rho) == 0, "Riccati ODE identity failed"

    # 2. Calibration identities for upper B_n and lower L_n
    a_up = n + sp.Rational(1, 2)
    s_up = sp.sqrt(a_up**2 + x**2)
    B_n = x / (a_up + s_up)
    assert sp.simplify(1 / B_n - B_n - (2 * n + 1) / x) == 0, "Upper calibration failed"
    assert sp.simplify((1 - ((2 * n + 1) / x) * B_n - B_n**2)) == 0, "Q(B_n)=0 failed"

    a_lo = n + 1
    s_lo = sp.sqrt(a_lo**2 + x**2)
    L_n = x / (a_lo + s_lo)
    assert sp.simplify(1 / L_n - L_n - (2 * n + 2) / x) == 0, "Lower calibration failed"

    # 3. Antitonicity factorizations
    fac_up = sp.simplify(((1 / r - r) - (1 / B - B)) * r * B - (B - r) * (1 + r * B))
    fac_lo = sp.simplify(((1 / L - L) - (1 / r - r)) * r * L - (r - L) * (1 + r * L))
    assert fac_up == 0 and fac_lo == 0, "Antitonicity factorization failed"

    # 4. Recurrence-psi identity: I0 - I2 = (2(n+1)/x) I1 => psi_n = 2(n+1) - x(rho_n - rho_{n+1})
    I2_sub = I0 - (2 * (n + 1) / x) * I1
    psi_expr = x * (I0 / I1 - I1 / I0)
    rhs_shift = 2 * (n + 1) - x * (I1 / I0 - I2_sub / I1)
    assert sp.simplify(psi_expr - rhs_shift) == 0, "Recurrence-psi identity failed"

    # 5. Dual psi-barrier touch derivative collapses
    Q_r = 1 - ((2 * n + 1) / x) * r - r**2
    psi_p = (1 / r - r) - x * (1 / r**2 + 1) * Q_r
    # Lower touch: (2n+1)/x = 1/r - r => replace (2n+1) by x*(1/r - r)
    touch_lo_rho_p = sp.simplify(Q_r.subs(2 * n + 1, x * (1 / r - r)))
    touch_lo_psi_p = sp.simplify(psi_p.subs(2 * n + 1, x * (1 / r - r)) - (1 / r - r))
    assert touch_lo_rho_p == 0 and touch_lo_psi_p == 0, "Lower touch collapse failed"
    # Upper touch: (2n+2)/x = 1/r - r => (2n+1) = x*(1/r - r) - 1
    touch_hi_rho_p = sp.simplify(Q_r.subs(2 * n + 1, x * (1 / r - r) - 1) - r / x)
    touch_hi_psi_p = sp.simplify(psi_p.subs(2 * n + 1, x * (1 / r - r) - 1) - (-2 * r))
    assert touch_hi_rho_p == 0 and touch_hi_psi_p == 0, "Upper touch collapse failed"

    # 6. Weighted Turan / phi-monotonicity exact algebraic factorization
    R0_inv = R1 + 2 * m / x
    R2_sub = 1 / R1 - 2 * (m + 1) / x
    phi_m = ((m - 1) * R0_inv**2 + (m + 1) * R1**2) / m
    phi_mp1 = (m / R1**2 + (m + 2) * R2_sub**2) / (m + 1)
    delta_fac = 2 * (
        (R1 + 1 / R1 - 3 / x) * (1 / R1 - R1 - (2 * m + 1) / x) + (2 * m + 1) / x**2
    )
    assert sp.simplify(phi_mp1 - phi_m - delta_fac) == 0, "phi-monotonicity factorization failed"

    # 7. Exact finite partial-sum recurrence & both formal derivative identities
    def S_partial(ord_n: int, N: int, sym_x: sp.Symbol) -> sp.Expr:
        return sum(
            (sym_x / 2) ** (ord_n + 2 * k) / (_fact(k) * _fact(ord_n + k))
            for k in range(N + 1)
        )

    for ord_n in range(5):
        for N in range(6):
            rec_diff = sp.simplify(
                S_partial(ord_n, N + 1, x)
                - S_partial(ord_n + 2, N, x)
                - (2 * (ord_n + 1) / x) * S_partial(ord_n + 1, N + 1, x)
            )
            assert rec_diff == 0, f"Partial-sum recurrence failed at n={ord_n}, N={N}"

            deriv_down = sp.simplify(
                sp.diff(S_partial(ord_n + 1, N, x), x)
                - (S_partial(ord_n, N, x) - ((ord_n + 1) / x) * S_partial(ord_n + 1, N, x))
            )
            assert deriv_down == 0, f"Partial-sum down-deriv failed at n={ord_n}, N={N}"

            deriv_up = sp.simplify(
                sp.diff(S_partial(ord_n, N + 1, x), x)
                - (S_partial(ord_n + 1, N, x) + (ord_n / x) * S_partial(ord_n, N + 1, x))
            )
            assert deriv_up == 0, f"Partial-sum up-deriv failed at n={ord_n}, N={N}"

    # 8. Exact Cauchy-product Turan coefficients (Thiruvenkatachar-Nanjundiah closed form)
    for ord_n in range(7):
        for mm in range(9):
            c_cauchy = Fraction(0)
            for j in range(mm + 1):
                c_cauchy += Fraction(
                    1,
                    _fact(j)
                    * _fact(ord_n + 1 + j)
                    * _fact(mm - j)
                    * _fact(ord_n + 1 + mm - j),
                ) - Fraction(
                    1,
                    _fact(j)
                    * _fact(ord_n + j)
                    * _fact(mm - j)
                    * _fact(ord_n + 2 + mm - j),
                )
            c_closed = Fraction(
                _fact(2 * ord_n + 2 * mm + 2),
                _fact(mm) * _fact(ord_n + 1 + mm) * _fact(ord_n + 2 + mm) * _fact(2 * ord_n + 2 + mm),
            )
            assert c_cauchy == c_closed and c_closed > 0, (
                f"Turan Cauchy coefficient mismatch at n={ord_n}, m={mm}"
            )

    # 9. Exact large-x Riccati asymptotic expansion coefficients for all n >= 0
    eps = sp.Symbol("eps", positive=True)  # eps = 1/x
    b2, b3 = sp.symbols("b2 b3")
    a_sym = n + sp.Rational(1, 2)
    rho_ser = 1 - a_sym * eps + b2 * eps**2 + b3 * eps**3
    # d/dx rho = -eps^2 * d/deps rho
    ric_res = sp.series(
        -eps**2 * sp.diff(rho_ser, eps) - (1 - 2 * a_sym * eps * rho_ser - rho_ser**2),
        eps,
        0,
        4,
    ).removeO()
    sol_b2 = sp.solve(sp.Poly(ric_res, eps).nth(2), b2)[0]
    assert sp.simplify(sol_b2 - (n**2 - sp.Rational(1, 4)) / 2) == 0, "Large-x rho_n coeff failed"
    rho_asymp = 1 - a_sym * eps + sol_b2 * eps**2
    psi_asymp = sp.series((1 / rho_asymp - rho_asymp) / eps, eps, 0, 2).removeO()
    assert sp.simplify(psi_asymp - (2 * n + 1 + (2 * n + 1) * eps / 2)) == 0, "Large-x psi_n coeff failed"
    B_asymp = sp.series(1 / (a_sym * eps + sp.sqrt(1 + a_sym**2 * eps**2)), eps, 0, 3).removeO()
    gap_asymp = sp.series(B_asymp - rho_asymp, eps, 0, 3).removeO()
    assert sp.simplify(gap_asymp - (2 * n + 1) * eps**2 / 4) == 0, "Large-x B_n - rho_n coeff failed"

    return {
        "riccati_ode": "verified_exact_zero",
        "upper_and_lower_calibrations": "verified_exact_zero",
        "antitonicity_factorizations": "verified_exact_zero",
        "recurrence_psi_shift": "verified_exact_zero",
        "dual_touch_derivative_collapses": "verified_exact_zero",
        "phi_monotonicity_factorization": "verified_exact_zero",
        "partial_sum_recurrence_and_derivatives": "verified_30_pairs_exact_zero",
        "turan_cauchy_product_coefficients": "verified_63_pairs_strictly_positive",
        "large_x_riccati_asymptotics": "verified_exact_zero",
    }


def bessel_I_enclosure(n: int, x: Fraction, min_extra_terms: int = 12) -> tuple[Fraction, Fraction]:
    """Return provably strict exact rational enclosure (lo, hi) with lo < I_n(x) < hi.

    Uses the alternating-free positive power series I_n(x) = sum_{k>=0} t_{n,k}(x)
    with proven geometric remainder tail t_{n,K+1} / (1 - r_{K+1}) once r_{K+1} <= 1/4.
    """
    assert n >= 0 and x > 0
    half_x = x / 2
    half_x_sq = half_x * half_x
    t = (half_x ** n) / _fact(n)
    total = t
    k = 0
    # Advance until term ratio r_{k+1} <= 1/4 and tail ratio < 10^-24
    threshold_inv = 10 ** 24
    t0 = t
    while True:
        k += 1
        t = t * half_x_sq / (k * (n + k))
        total += t
        r_next = half_x_sq / ((k + 1) * (n + k + 1))
        if k >= min_extra_terms and r_next <= Fraction(1, 4):
            t_next = t * r_next
            rem_hi = t_next / (1 - r_next)
            if rem_hi * threshold_inv <= t0:
                return total, total + rem_hi


def verify_rational_grid() -> dict:
    """Certify the two-sided Amos sandwich and all four consumers on a 120-point exact rational grid."""
    orders = [0, 1, 2, 3, 4, 5, 8, 12, 16, 20]
    xs = [
        Fraction(1, 100),
        Fraction(1, 10),
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(1, 1),
        Fraction(2, 1),
        Fraction(4, 1),
        Fraction(6, 1),
        Fraction(10, 1),
        Fraction(15, 1),
        Fraction(25, 1),
        Fraction(40, 1),
    ]

    min_lower_slack: Fraction | None = None
    min_lower_point: tuple[int, str] | None = None
    min_upper_slack: Fraction | None = None
    min_upper_point: tuple[int, str] | None = None
    min_phi_gap: Fraction | None = None
    min_phi_point: tuple[int, str] | None = None

    certified_rows = []
    phi_checked = 0

    for n in orders:
        for x in xs:
            I0_lo, I0_hi = bessel_I_enclosure(n, x)
            I1_lo, I1_hi = bessel_I_enclosure(n + 1, x)
            I2_lo, I2_hi = bessel_I_enclosure(n + 2, x)

            rho0_lo = I1_lo / I0_hi
            rho0_hi = I1_hi / I0_lo
            rho1_lo = I2_lo / I1_hi
            rho1_hi = I2_hi / I1_lo

            # Exact enclosure of psi_n(x) = x * (1/rho_n - rho_n), strictly decreasing in rho_n > 0
            psi_lo = x * (1 / rho0_hi - rho0_hi)
            psi_hi = x * (1 / rho0_lo - rho0_lo)

            lower_barrier = Fraction(2 * n + 1, 1)
            upper_barrier = Fraction(2 * n + 2, 1)

            # 1. Two-sided strip 2n+1 < psi_n(x) < 2n+2 (equivalent to L_n(x) < rho_n(x) < B_n(x))
            slack_lo = psi_lo - lower_barrier
            slack_hi = upper_barrier - psi_hi
            assert slack_lo > 0, f"Lower psi barrier failed at n={n}, x={x}"
            assert slack_hi > 0, f"Upper psi barrier failed at n={n}, x={x}"

            # 1b. Quantitative large-x decay barrier: for x >= 2n+2, psi_n(x) < 2n+1 + (2n+2)/x
            if x >= Fraction(2 * n + 2, 1):
                assert psi_hi < lower_barrier + Fraction(2 * n + 2, 1) / x, (
                    f"Large-x decay barrier failed at n={n}, x={x}"
                )

            # Also verify radical squared inequalities directly without sqrt:
            # rho < x/(a+s) <=> (x/rho - a)^2 > a^2 + x^2 (with x/rho > a)
            a_up = Fraction(2 * n + 1, 2)
            assert x / rho0_hi > a_up
            assert (x / rho0_hi - a_up) ** 2 > a_up ** 2 + x ** 2
            a_lo = Fraction(n + 1, 1)
            assert x / rho0_lo > a_lo
            assert (x / rho0_lo - a_lo) ** 2 < a_lo ** 2 + x ** 2

            # 2. Strict Turan inequality: I_n * I_{n+2} < I_{n+1}^2
            assert I0_hi * I2_hi < I1_lo * I1_lo, f"Turan failed at n={n}, x={x}"

            # 3. Unit-step inequality: 0 < rho_n - rho_{n+1} < 1/x
            assert rho0_lo - rho1_hi > 0
            assert rho0_hi - rho1_lo < 1 / x

            # 4. Log-derivative strict order-monotonicity
            assert rho0_hi + Fraction(n, 1) / x < rho1_lo + Fraction(n + 1, 1) / x

            # 5. Weighted Turan / phi-monotonicity for m = n >= 1
            phi_gap_str = None
            if n >= 1:
                Im1_lo, Im1_hi = bessel_I_enclosure(n - 1, x)
                rhom1_lo = I0_lo / Im1_hi
                rhom1_hi = I0_hi / Im1_lo
                phi_m_hi = (
                    Fraction(n - 1, 1) / (rhom1_lo * rhom1_lo)
                    + Fraction(n + 1, 1) * (rho0_hi * rho0_hi)
                ) / n
                phi_mp1_lo = (
                    Fraction(n, 1) / (rho0_hi * rho0_hi)
                    + Fraction(n + 2, 1) * (rho1_lo * rho1_lo)
                ) / (n + 1)
                phi_gap = phi_mp1_lo - phi_m_hi
                assert phi_gap > 0, f"phi-monotonicity failed at m={n}, x={x}"
                phi_checked += 1
                phi_gap_str = _frac_to_decimal_str(phi_gap, 10)
                if min_phi_gap is None or phi_gap < min_phi_gap:
                    min_phi_gap = phi_gap
                    min_phi_point = (n, str(x))

            if min_lower_slack is None or slack_lo < min_lower_slack:
                min_lower_slack = slack_lo
                min_lower_point = (n, str(x))
            if min_upper_slack is None or slack_hi < min_upper_slack:
                min_upper_slack = slack_hi
                min_upper_point = (n, str(x))

            if (n, x) in {
                (0, Fraction(1, 4)),
                (0, Fraction(1, 1)),
                (0, Fraction(10, 1)),
                (0, Fraction(40, 1)),
                (1, Fraction(1, 4)),
                (1, Fraction(2, 1)),
                (2, Fraction(4, 1)),
                (5, Fraction(10, 1)),
                (20, Fraction(40, 1)),
            }:
                certified_rows.append(
                    {
                        "n": n,
                        "x": str(x),
                        "rho_lo": _frac_to_decimal_str(rho0_lo, 12),
                        "rho_hi": _frac_to_decimal_str(rho0_hi, 12),
                        "psi_lo": _frac_to_decimal_str(psi_lo, 12),
                        "psi_hi": _frac_to_decimal_str(psi_hi, 12),
                        "psi_minus_2n1": _frac_to_decimal_str(slack_lo, 10),
                        "2n2_minus_psi": _frac_to_decimal_str(slack_hi, 10),
                        "phi_gap_lo": phi_gap_str,
                    }
                )

    assert min_lower_slack is not None and min_lower_point is not None
    assert min_upper_slack is not None and min_upper_point is not None
    assert min_phi_gap is not None and min_phi_point is not None

    return {
        "grid_points": len(orders) * len(xs),
        "orders": orders,
        "xs": [str(v) for v in xs],
        "phi_points_certified": phi_checked,
        "min_psi_minus_2n1": {
            "n": min_lower_point[0],
            "x": min_lower_point[1],
            "value_dec": _frac_to_decimal_str(min_lower_slack, 12),
        },
        "min_2n2_minus_psi": {
            "n": min_upper_point[0],
            "x": min_upper_point[1],
            "value_dec": _frac_to_decimal_str(min_upper_slack, 12),
        },
        "min_phi_gap": {
            "m": min_phi_point[0],
            "x": min_phi_point[1],
            "value_dec": _frac_to_decimal_str(min_phi_gap, 12),
        },
        "highlighted_rows": certified_rows,
    }


def run_all(out_path: Path | None = None) -> dict:
    sym = verify_symbolic_identities()
    grid = verify_rational_grid()
    report = {
        "status": "PASS",
        "zero_float_exact": True,
        "symbolic_identities": sym,
        "rational_grid_certification": grid,
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return report


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out = root / "data" / "verification_certificates.json"
    res = run_all(out)
    print(
        f"Exact verification PASSED: {res['rational_grid_certification']['grid_points']} grid points, "
        f"min(psi-(2n+1))={res['rational_grid_certification']['min_psi_minus_2n1']['value_dec']} "
        f"at n={res['rational_grid_certification']['min_psi_minus_2n1']['n']}, "
        f"x={res['rational_grid_certification']['min_psi_minus_2n1']['x']}; "
        f"min((2n+2)-psi)={res['rational_grid_certification']['min_2n2_minus_psi']['value_dec']} "
        f"at n={res['rational_grid_certification']['min_2n2_minus_psi']['n']}, "
        f"x={res['rational_grid_certification']['min_2n2_minus_psi']['x']}."
    )
