"""Generate publication-grade vector PDF figures for ARR-2026-17K7KRR6NH9ZVAEJ (v2)."""
from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 50


def rho_mp(n: int, x: float) -> float:
    xv = mp.mpf(str(x))
    return float(mp.besseli(n + 1, xv) / mp.besseli(n, xv))


def psi_mp(n: int, x: float) -> float:
    xv = mp.mpf(str(x))
    r = mp.besseli(n + 1, xv) / mp.besseli(n, xv)
    return float(xv * (1 / r - r))


def B_upper(n: int, x: float) -> float:
    a = n + 0.5
    return x / (a + np.sqrt(a * a + x * x))


def L_lower(n: int, x: float) -> float:
    a = n + 1.0
    return x / (a + np.sqrt(a * a + x * x))


def phi_mp(m: int, x: float) -> float:
    xv = mp.mpf(str(x))
    r0 = mp.besseli(m, xv) / mp.besseli(m - 1, xv)
    r1 = mp.besseli(m + 1, xv) / mp.besseli(m, xv)
    return float(((m - 1) / (r0 * r0) + (m + 1) * (r1 * r1)) / m)


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.6,
        "figure.dpi": 300,
    })


def make_fig1(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), constrained_layout=True)

    # Panel (a): Shifted psi_n(x) - (2n+1) inside invariant strip (0, 1)
    xs = np.geomspace(0.01, 40.0, 220)
    colors = ["#1b4f72", "#2e86c1", "#148f77", "#d35400", "#7d3c98"]
    orders = [0, 1, 2, 5, 10]

    ax1.axvspan(0.01, 0.25, color="#e8f4f8", alpha=0.85, label=r"Uniform zone $0 < x \leq 1/4$")
    ax1.axvline(0.25, color="#5d6d7e", linestyle=":", linewidth=1.0)
    ax1.axhline(0.0, color="#c0392b", linestyle="--", linewidth=1.2, label=r"Lower barrier $\psi_n = 2n+1$ ($\psi_n' > 0$)")
    ax1.axhline(1.0, color="#1e8449", linestyle="--", linewidth=1.2, label=r"Upper barrier $\psi_n = 2n+2$ ($\psi_n' < 0$)")

    for n, col in zip(orders, colors):
        ys = [psi_mp(n, float(x)) - (2 * n + 1) for x in xs]
        ax1.plot(xs, ys, color=col, label=rf"$n = {n}$")

    # Small barrier arrows
    for xp in [0.8, 4.0, 18.0]:
        ax1.annotate("", xy=(xp, 0.08), xytext=(xp, -0.02),
                     arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1))
        ax1.annotate("", xy=(xp, 0.92), xytext=(xp, 1.02),
                     arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.1))

    ax1.set_xscale("log")
    ax1.set_xlim(0.01, 40.0)
    ax1.set_ylim(-0.08, 1.12)
    ax1.set_xlabel(r"$x$ (log scale)")
    ax1.set_ylabel(r"$\psi_n(x) - (2n+1)$")
    ax1.set_title(r"(a) Dual $\psi$-barrier invariant strip $(2n+1,\, 2n+2)$")
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="lower left", ncol=2, frameon=True, framealpha=0.92)

    # Panel (b): Two-sided Amos sandwich L_n(x) < rho_n(x) < B_n(x)
    xs2 = np.linspace(0.02, 10.0, 220)
    pal2 = [("#1b4f72", "#aed6f1"), ("#b03a2e", "#f5b7b1"), ("#196f3d", "#a9dfbf")]
    for n, (c_line, c_fill) in zip([0, 1, 2], pal2):
        r_vals = np.array([rho_mp(n, float(x)) for x in xs2])
        b_vals = np.array([B_upper(n, float(x)) for x in xs2])
        l_vals = np.array([L_lower(n, float(x)) for x in xs2])
        ax2.fill_between(xs2, l_vals, b_vals, color=c_fill, alpha=0.55)
        ax2.plot(xs2, r_vals, color=c_line, linewidth=1.7, label=rf"$\rho_{n}(x) = I_{{{n+1}}}/I_{n}$")
        ax2.plot(xs2, b_vals, color=c_line, linestyle="--", linewidth=0.9, alpha=0.8)
        ax2.plot(xs2, l_vals, color=c_line, linestyle=":", linewidth=0.9, alpha=0.8)

    # Mark exact Pythagorean calibration witnesses
    ax2.scatter([2.0], [0.5], color="#b03a2e", s=38, zorder=6, marker="o",
                edgecolors="black", linewidths=0.7)
    ax2.annotate(r"$B_1(2) = \frac{1}{2}$", xy=(2.0, 0.5), xytext=(2.4, 0.36),
                 fontsize=8.3, arrowprops=dict(arrowstyle="->", lw=0.8, color="#333333"))
    ax2.scatter([4.0], [0.5], color="#196f3d", s=38, zorder=6, marker="s",
                edgecolors="black", linewidths=0.7)
    ax2.annotate(r"$L_2(4) = \frac{1}{2}$", xy=(4.0, 0.5), xytext=(4.8, 0.34),
                 fontsize=8.3, arrowprops=dict(arrowstyle="->", lw=0.8, color="#333333"))

    ax2.set_xlim(0.0, 10.0)
    ax2.set_ylim(0.0, 1.02)
    ax2.set_xlabel(r"$x$")
    ax2.set_ylabel(r"Ratio value")
    ax2.set_title(r"(b) Two-sided Amos sandwich $L_n(x) < \rho_n(x) < B_n(x)$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(out_dir / "fig1_dual_barrier.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), constrained_layout=True)

    # Panel (a): Tightness gaps B_n - rho_n (solid) and rho_n - L_n (dashed) on log-log axes
    xs = np.geomspace(0.05, 40.0, 180)
    cols = ["#1b4f72", "#b03a2e", "#196f3d", "#7d3c98"]
    for n, col in zip([0, 1, 5, 20], cols):
        up_gap = [B_upper(n, float(x)) - rho_mp(n, float(x)) for x in xs]
        lo_gap = [rho_mp(n, float(x)) - L_lower(n, float(x)) for x in xs]
        ax1.plot(xs, up_gap, color=col, linestyle="-", label=rf"$B_{{{n}}} - \rho_{{{n}}}$")
        ax1.plot(xs, lo_gap, color=col, linestyle="--", alpha=0.75)

    # Reference slope x^{-2}
    xref = np.geomspace(5.0, 35.0, 30)
    ax1.plot(xref, 0.5 * xref ** (-2), color="#2c3e50", linestyle=":", linewidth=1.2, label=r"$\propto x^{-2}$")

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(0.05, 40.0)
    ax1.set_xlabel(r"$x$ (log scale)")
    ax1.set_ylabel(r"Sandwich gap (solid: upper, dashed: lower)")
    ax1.set_title(r"(a) Exact tightness of $L_n < \rho_n < B_n$ across orders")
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="lower left", ncol=2, frameon=True, framealpha=0.92)

    # Panel (b): Unconditional consumer margins: log-deriv gap and phi_{m+1} - phi_m
    xs_c = np.geomspace(0.15, 20.0, 160)
    for m, col in zip([1, 2, 5], ["#1b4f72", "#d35400", "#196f3d"]):
        phi_gaps = [phi_mp(m + 1, float(x)) - phi_mp(m, float(x)) for x in xs_c]
        log_gaps = [
            (rho_mp(m + 1, float(x)) + (m + 1) / float(x))
            - (rho_mp(m, float(x)) + m / float(x))
            for x in xs_c
        ]
        ax2.plot(xs_c, phi_gaps, color=col, linestyle="-", label=rf"$\varphi_{{{m+1}}} - \varphi_{{{m}}}$")
        ax2.plot(xs_c, log_gaps, color=col, linestyle="--", label=rf"$(\log I_{{{m+1}}})' - (\log I_{{{m}}})'$")

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(0.15, 20.0)
    ax2.set_xlabel(r"$x$ (log scale)")
    ax2.set_ylabel(r"Positive consumer margin (log scale)")
    ax2.set_title(r"(b) Unconditional consumer margins ($\varphi$-step & log-deriv)")
    ax2.grid(True, which="major", alpha=0.25)
    ax2.legend(loc="upper right", ncol=2, fontsize=7.6, frameon=True, framealpha=0.92)

    fig.savefig(out_dir / "fig2_consumers_slack.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    out_dir = Path(__file__).resolve().parent.parent / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    configure_style()
    make_fig1(out_dir)
    make_fig2(out_dir)
    print(f"Generated vector PDF figures in {out_dir}")


if __name__ == "__main__":
    main()
