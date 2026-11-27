#!/usr/bin/env python3
"""
generate_figures.py
Generates 3 publication-quality 300-DPI figures for Paper 139:
  fig1_cs_vs_pinsker_and_gadget_scaling.png
  fig2_delta_nfce_and_exp_lp_gap.png
  fig3_totality_b_ary_and_subquadratic_slack.png
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def ceil_pow2(x: float) -> int:
    n = max(1, math.ceil(x))
    return 1 << (n - 1).bit_length()


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

    # Panel (a): Rational Cauchy-Schwarz zeta_CS vs Pinsker sqrt(0.5 ln u)
    u = np.linspace(1.001, 4.0, 500)
    zeta_cs = 0.5 * np.sqrt(u - 1.0)
    zeta_pinsker = np.sqrt(0.5 * np.log(u))
    zeta_pade = np.sqrt((u - 1.0) / (u + 1.0))

    ax1.plot(u, zeta_pinsker, color="#c0392b", lw=2.2, label=r"Pinsker $\sqrt{\frac{1}{2}\ln(\kappa/m^2)}$ (Lem. 18)")
    ax1.plot(u, zeta_cs, color="#1f618d", lw=2.4, label=r"Rational CS $\frac{1}{2}\sqrt{\kappa/m^2 - 1}$ (Thm. 3.1)")
    ax1.plot(u, zeta_pade, color="#27ae60", lw=1.6, ls="--", label="Rational Padé LB " + r"$\sqrt{\frac{u-1}{u+1}}$ ($u<3$)")

    # Mark exact crossover u* ~ 3.51286
    u_star = 3.5128624
    z_star = 0.5 * math.sqrt(u_star - 1.0)
    ax1.axvline(u_star, color="#7f8c8d", ls=":", lw=1.2)
    ax1.scatter([u_star], [z_star], color="#2c3e50", zorder=5, s=36)
    ax1.annotate(
        r"Crossover $u^\star \approx 3.513$",
        xy=(u_star, z_star),
        xytext=(2.30, 0.90),
        arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.0),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fdfefe", ec="#bdc3c7", lw=0.8),
    )
    ax1.annotate(
        r"$\sqrt{2}\times$ sharper as $u \to 1^+$",
        xy=(1.35, 0.5 * math.sqrt(0.35)),
        xytext=(1.10, 0.72),
        arrowprops=dict(arrowstyle="->", color="#1f618d", lw=1.0),
        fontsize=8.5,
        color="#1f618d",
        bbox=dict(boxstyle="round,pad=0.22", fc="#fdfefe", ec="#aed6f1", lw=0.8),
    )
    ax1.set_title("(a) Rational Cauchy\u2013Schwarz vs. Pinsker Decoding")
    ax1.set_xlabel(r"Support excess ratio $u = \kappa / m^2$")
    ax1.set_ylabel(r"Decoded Nash regret bound $\zeta$")
    ax1.set_xlim(1.0, 4.0)
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Gadget support bound kappa_d reduction (64x smaller!)
    rs = np.arange(2, 31)
    kd_old = np.array([(ceil_pow2(8 * r**3) + r - 1) ** 2 for r in rs], dtype=float)
    kd_new = np.array([(ceil_pow2(r**3) + r - 1) ** 2 for r in rs], dtype=float)
    V_old = np.array([6 * ceil_pow2(8 * r**3) + r**2 + r - 3 for r in rs], dtype=float)
    V_new = np.array([6 * ceil_pow2(r**3) + r**2 + r - 3 for r in rs], dtype=float)

    ax2.semilogy(rs, kd_old, color="#c0392b", lw=2.0, label=r"Cheval et al. $\kappa_d$ ($m = 2^{\lceil\log_2(8r^3)\rceil}$)")
    ax2.semilogy(rs, kd_new, color="#1f618d", lw=2.2, label=r"Theorem 3.1 $\kappa_d$ ($m = 2^{\lceil\log_2(r^3)\rceil}$, $\sim 64\times$ smaller)")
    ax2.semilogy(rs, V_old, color="#e67e22", lw=1.7, ls="--", label=r"Cheval et al. $|V|$")
    ax2.semilogy(rs, V_new, color="#16a085", lw=1.9, ls="--", label=r"Theorem 3.1 $|V|$ ($\sim 8\times$ smaller)")
    ax2.fill_between(rs, kd_new, kd_old, color="#1f618d", alpha=0.09)
    ax2.set_title(r"(b) Exact Reduction Gadget Size & Support Bound")
    ax2.set_xlabel(r"Source bimatrix dimension $r$")
    ax2.set_ylabel(r"Gadget size $|V|$ and support bound $\kappa_d$ (log scale)")
    ax2.set_xlim(2, 30)
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig1_cs_vs_pinsker_and_gadget_scaling.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

    # Panel (a): Inverse-polynomial delta-NFCE tolerance & decoded regret vs 1/r
    rs = np.arange(5, 36)
    target = 1.0 / rs
    zeta_kd = []
    zeta_kV = []
    for r in rs:
        m_d = ceil_pow2(4 * r**3)
        del_d = 1.0 / (2048.0 * (r**8))
        kd = (m_d + r - 1) ** 2
        z_d = 2.0 * (m_d**2 + 1) * del_d + 0.5 * math.sqrt(kd / (m_d**2) - (1.0 - 2.0 * m_d**2 * del_d) ** 2)
        zeta_kd.append(z_d)

        m_v = ceil_pow2(4 * r**4)
        del_v = 1.0 / (2048.0 * (r**10))
        V = 6 * m_v + r**2 + r - 3
        kV = (V * V) // 36
        z_v = 2.0 * (m_v**2 + 1) * del_v + 0.5 * math.sqrt(kV / (m_v**2) - (1.0 - 2.0 * m_v**2 * del_v) ** 2)
        zeta_kV.append(z_v)

    ax1.semilogy(rs, target, color="#2c3e50", lw=2.2, ls="-", label=r"PPAD-hard target $1/r$ (Chen et al.)")
    ax1.semilogy(rs, zeta_kd, color="#1f618d", lw=2.0, marker="o", ms=3.5, markevery=3,
                 label=r"$\zeta(\kappa_d, m, \delta)$ at $\delta = (2048 r^8)^{-1}$")
    ax1.semilogy(rs, zeta_kV, color="#27ae60", lw=2.0, ls="--", marker="s", ms=3.5, markevery=3,
                 label=r"$\zeta(\kappa_+, m, \delta)$ at $\delta = (2048 r^{10})^{-1}$")
    ax1.fill_between(rs, zeta_kd, target, color="#1f618d", alpha=0.08)
    ax1.set_title(r"(a) Robust $\delta$-NFCE Decoding Strictly Below $1/r$")
    ax1.set_xlabel(r"Source bimatrix dimension $r$")
    ax1.set_ylabel(r"Decoded weak-Nash regret bound (log scale)")
    ax1.set_xlim(5, 35)
    ax1.grid(True, which="both", alpha=0.22)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Exponential LP gap t*(S_m) = 1/(2^{m+5}-14m-30) vs Hadamard bounds (L_Gamma = B = 1)
    ms = np.arange(1, 13)
    ks = 6 * ms + 2
    bits_exact = np.array([math.log2((1 << (int(m) + 5)) - 14 * int(m) - 30) for m in ms])
    bits_sharp = np.array([0.5 * math.log2(k) + 0.5 * k * math.log2(k + 1) for k in ks])
    bits_old = np.array([(k + 1) * math.log2(k + 1) for k in ks])

    ax2.plot(ks, bits_old, color="#c0392b", lw=2.0, ls="--", label=r"Lemma 14 bound $\log_2(1/\eta)$ ($B=1$)")
    ax2.plot(ks, bits_sharp, color="#1f618d", lw=2.2, label=r"Theorem 5.1A $\log_2(1/\eta_{\mathrm{sharp}})$ ($2\times$ fewer bits)")
    ax2.plot(ks, bits_exact, color="#27ae60", lw=2.4, marker="o", ms=4.0,
             label=r"Theorem 5.1B exact family $\log_2(1/t^\star(S_m)) = \Theta(|S_m|)$")
    ax2.fill_between(ks, bits_sharp, bits_old, color="#c0392b", alpha=0.08)
    ax2.set_title(r"(b) LP Gap Bit-Length ($B = L_\Gamma = 1$): Upper vs. Lower")
    ax2.set_xlabel(r"Support size $|S_m| = 6m + 2$")
    ax2.set_ylabel(r"Precision bit-length $\log_2(1/t)$")
    ax2.set_xlim(8, 74)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig2_delta_nfce_and_exp_lp_gap.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

    # Panel (a): b-ary matching tree asymptotic density (1/slope^2) vs universal 1/4 totality
    bs = np.arange(2, 13)
    slopes = (bs**2 + bs) / (bs - 1.0)
    densities = 1.0 / (slopes**2)
    colors = ["#1f618d" if b in (2, 3) else "#95a5a6" for b in bs]
    bars = ax1.bar(bs, densities * 100.0, color=colors, edgecolor="#2c3e50", lw=0.8, width=0.68)
    ax1.axhline(100.0 / 36.0, color="#1f618d", ls="--", lw=1.4, label=r"Optimal $b$-ary density $1/36 \approx 2.78\%$ ($b \in \{2,3\}$)")
    for b, d in zip(bs[:4], densities[:4]):
        ax1.text(b, d * 100.0 + 0.08, f"{d*100:.2f}%", ha="center", va="bottom", fontsize=8, color="#2c3e50")
    ax1.set_title(r"(a) Unique $1/36$ Optimality Over $b$-ary Matching Trees")
    ax1.set_xlabel(r"Branching radix $b$ ($m = b^k$ labels)")
    ax1.set_ylabel(r"Asymptotic support density $m^2 / |V_M|^2$ (%)")
    ax1.set_xticks(bs)
    ax1.set_ylim(0, 3.45)
    ax1.grid(True, axis="y", alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Infinite kappa_V failure deficit on Gamma_match(k) & subquadratic-slack phase boundary
    ks = np.arange(1, 13)
    ms = np.array([2**k for k in ks], dtype=float)
    deficits = np.array([m**2 - ((6 * int(m) - 5) ** 2) // 36 for m in ms], dtype=float)
    # Also plot universal totality cap floor((6m-5)^2 / 4) vs kappa_d = m^2 vs kappa_V
    cap_quarter = np.array([((6 * int(m) - 5) ** 2) // 4 for m in ms], dtype=float)
    kV_vals = np.array([((6 * int(m) - 5) ** 2) // 36 for m in ms], dtype=float)
    kd_vals = ms**2

    ax2.semilogy(ks, cap_quarter, color="#27ae60", lw=2.1, label=r"Universal totality $\lfloor |V|^2/4 \rfloor$ (Thm. 6.1, Part 1)")
    ax2.semilogy(ks, kd_vals, color="#1f618d", lw=2.2, label=r"Exact NFCE minimum $\kappa_d = m^2$ on $\Gamma_{\mathrm{match}}(k)$")
    ax2.semilogy(ks, kV_vals, color="#c0392b", lw=2.0, ls="--", label=r"Infeasible $\kappa_V = \lfloor |V|^2/36 \rfloor < m^2$ (Thm. 6.1, Part 2)")
    ax2.semilogy(ks, deficits, color="#8e44ad", lw=1.8, ls=":", marker="^", ms=4.0,
                 label=r"Infeasibility deficit $m^2 - \kappa_V = \lceil \frac{5m}{3} - \frac{25}{36}\rceil$")
    ax2.set_title(r"(b) Totality Gap & Infinite $\kappa_V$-Failure Family $\Gamma_{\mathrm{match}}(k)$")
    ax2.set_xlabel(r"Matching-tree depth $k$ ($m = 2^k$, $|V| = 6m - 5$)")
    ax2.set_ylabel(r"Support size / deficit (log scale)")
    ax2.set_xticks(ks)
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig3_totality_b_ary_and_subquadratic_slack.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)
