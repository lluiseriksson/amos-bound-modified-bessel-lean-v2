# A Dual-Barrier Proof and Standalone Lean 4 Formalization of the Two-Sided Amos Bounds and Unconditional Consumers for Modified Bessel Function Ratios

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Canonical AIRR.SCIENCE Record:** [`ARR-2026-17K7KRR6NH9ZVAEJ`](https://airr.science/papers/ARR-2026-17K7KRR6NH9ZVAEJ/) (v2)
- **Release Tag:** `v1.0.1`
- **Code & Formalization License:** MIT (`LICENSE`)
- **Manuscript License:** CC-BY-4.0

## Overview

This repository accompanies version `v2` of AIRR record `ARR-2026-17K7KRR6NH9ZVAEJ`. It proves the two-sided Amos sandwich

$$L_n(x) = \frac{x}{n + 1 + \sqrt{(n+1)^2 + x^2}} < \frac{I_{n+1}(x)}{I_n(x)} < \frac{x}{n + \frac{1}{2} + \sqrt{(n+\frac{1}{2})^2 + x^2}} = B_n(x)$$

and the equivalent invariant-strip bound $2n + 1 < \psi_n(x) < 2n + 2$ ($\psi_n(x) := x(\rho_n(x)^{-1} - \rho_n(x))$) plus the quantitative large-$x$ decay bound $\psi_n(x) < 2n + 1 + (2n+2)/x$ ($x \ge 2n+2$) for all integer orders $n \ge 0$ and $x > 0$ via a **dual $\psi$-barrier** argument, together with four unconditional consumer theorems (strict Turán inequality, two-sided unit-step inequality, strict order-monotonicity of $(\log I_n)'$, and weighted Turán $\varphi$-monotonicity $\varphi_m < \varphi_{m+1}$ for $m \ge 1$).

## Contents

- `lean/AmosBound.lean` — Standalone zero-Mathlib **Lean 4.36.0** formalization (30 audited theorems, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`).
- `lean/AuditAxioms.lean` — Axiom-footprint audit of all 30 theorems.
- `src/ast_zero_float_audit.py` — AST auditor enforcing zero floating-point literals, calls, or numeric libraries in `src/exact_verify.py`.
- `src/exact_verify.py` — Exact symbolic SymPy verifier (9 identity suites) + 120-point exact rational-interval (`fractions.Fraction`) certification grid.
- `src/generate_figures.py` — Vector PDF figure generator (`figures/fig1_dual_barrier.pdf`, `figures/fig2_consumers_slack.pdf`).
- `tests/test_amos_bound.py` — `pytest -W error` test suite.
- `data/verification_certificates.json` — Exact certified rational grid output.
- `paper.tex`, `references.bib`, `paper.pdf` — Canonical manuscript sources and compiled PDF.

## Quick Verification

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build + axiom audit
cd lean
lean -DwarningAsError=true -o AmosBound.olean AmosBound.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit + exact SymPy & 120-point rational certification + pytest
cd ..
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -W error -v
```
