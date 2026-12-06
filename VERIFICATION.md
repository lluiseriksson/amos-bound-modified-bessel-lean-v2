# Verification Record — ARR-2026-17K7KRR6NH9ZVAEJ (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Kernel Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib dependencies; imports only `Init.Grind.Ring` and `Init.Grind.Ordered`).
- **Command:**
  ```bash
  cd lean
  lean -DwarningAsError=true -o AmosBound.olean AmosBound.lean
  LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
  ```
- **Outcome:** Exit code `0`, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`.
- **Audited theorems (30 total):**
  - Axiom-free (`does not depend on any axioms`): `fact_pos`, `pythagorean_upper_witness_n1_x2`, `pythagorean_lower_witness_n2_x4`.
  - Standard Lean 4 axioms only (`[propext, Classical.choice, Quot.sound]`): `besselTerm_pos`, `besselTerm_step`, `besselTerm_le_geometric`, `besselTerm_zero_succ`, `besselTerm_turan_zero`, `besselTerm_recurrence_step`, `besselPartialSum_recurrence`, `besselPartialSum_deriv_down`, `besselPartialSum_deriv_up`, `amos_calibration`, `riccatiQ_amos_root`, `riccatiQ_pos_of_lt`, `psi_gt_iff_lt_upper`, `psi_lt_iff_gt_lower`, `psi_eq_turan_shift`, `zone_q_bounds`, `zone_psi_gt_lower`, `zone_psi_lt_upper`, `lower_touch_deriv_pos`, `upper_touch_deriv_neg`, `large_x_touch_deriv_neg`, `lower_barrier_global`, `upper_barrier_global`, `turan_inequality_of_psi_lt`, `unit_step_and_logderiv_of_psi_gt`, `amos_smallness_of_psi_gt`, `phi_monotonicity_of_psi_gt`.

## 2. AST-Audited Zero-Float Exact Symbolic & Rational-Interval Verification

- **AST Audit:** `python3 src/ast_zero_float_audit.py` — `0` violations (`exact_verify.py` contains zero floating-point literals, calls, or numeric libraries).
- **Symbolic Identities (SymPy):** All 9 exact suites passed (Riccati ODE, upper/lower calibrations, antitonicity factorizations, recurrence-$\psi$ shift, dual touch collapses, $\varphi$-monotonicity factorization, 30 partial-sum recurrence/derivative pairs, 63 Thiruvenkatachar–Nanjundiah Cauchy-product Turán coefficients, and exact large-$x$ Riccati asymptotic coefficients).
- **Exact Rational Grid (`fractions.Fraction`):** 120 grid points ($n \in \{0,1,2,3,4,5,8,12,16,20\}$, $x \in \{1/100, 1/10, 1/4, 1/2, 1, 2, 4, 6, 10, 15, 25, 40\}$), 108 $\varphi$-step points ($m \ge 1$), all certified strictly (`data/verification_certificates.json`).
- **Test Suite:** `pytest -W error -v` — `4 passed`, `0 warnings`.
