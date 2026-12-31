#!/usr/bin/env python3
"""
Generate 3 publication-quality figures for discrete-path-cycle-green-diagonal-minimax.
Pure NumPy + Matplotlib (no SciPy).
"""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker

FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def path_L(N, alpha, beta):
    L = np.zeros((N, N))
    for i in range(N):
        if i > 0:
            L[i, i] += 1.0
            L[i, i - 1] = -1.0
        if i < N - 1:
            L[i, i] += 1.0
            L[i, i + 1] = -1.0
    L[0, 0] += alpha
    L[N - 1, N - 1] += beta
    return L


def solve_path(N, alpha, beta, M):
    a_arr = [1.0 / (1.0 / alpha + i) for i in range(N)]
    b_arr = [1.0 / (1.0 / beta + (N - 1 - i)) for i in range(N)]
    for i in range(N):
        ok = True
        if i > 0 and M + b_arr[i] > a_arr[i - 1] + 1e-12:
            ok = False
        if i < N - 1 and M + a_arr[i] > b_arr[i + 1] + 1e-12:
            ok = False
        if ok:
            w = np.zeros(N)
            w[i] = M
            return (i, i), 1.0 / (M + a_arr[i] + b_arr[i]), w
    for l in range(N):
        for r in range(l + 1, N):
            n = r - l + 1
            B = M + a_arr[l] + b_arr[r]
            t = (B - 2.0 + math.sqrt((2.0 - B) ** 2 + 4.0 * n * B)) / (2.0 * n)
            if t < max(a_arr[l], b_arr[r]) - 1e-12:
                continue
            if l > 0 and t > a_arr[l - 1] + 1e-12:
                continue
            if r < N - 1 and t > b_arr[r + 1] + 1e-12:
                continue
            S = (1.0 + t) / (t * (2.0 + t))
            w = np.zeros(N)
            w[l] = t - a_arr[l]
            w[r] = t - b_arr[r]
            for j in range(l + 1, r):
                w[j] = t ** 2 / (1.0 + t)
            return (l, r), S, w
    raise RuntimeError("No feasible core")


def make_fig1():
    """Figure 1: Optimal weights w_* and Green diagonal G_jj on P_8(alpha=0.3, beta=1.2)."""
    N, alpha, beta = 8, 0.3, 1.2
    L = path_L(N, alpha, beta)
    xs = np.arange(1, N + 1)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), dpi=300)

    cases = [
        (0.05, "#1f77b4", "o-", r"$M = 0.05$ (core $[3,4]$)"),
        (0.60, "#2ca02c", "s--", r"$M = 0.60$ (core $[1,6]$)"),
        (3.00, "#d62728", "^-", r"$M = 3.00$ (core $[1,7]$)"),
    ]
    for M, col, fmt, lbl in cases:
        _, S, w = solve_path(N, alpha, beta, M)
        G_diag = np.diag(np.linalg.inv(L + np.diag(w)))
        ax1.plot(xs, w, fmt, color=col, lw=1.8, ms=5.5, label=lbl)
        ax2.plot(xs, G_diag, fmt, color=col, lw=1.8, ms=5.5, label=rf"$M={M:.2f}$: $S_*={S:.3f}$")
        ax2.axhline(S, color=col, ls=":", lw=1.0, alpha=0.65)

    ax1.set_title(r"Optimal weight profile $w_*$ on $P_8$ ($\alpha=0.3, \beta=1.2$)")
    ax1.set_xlabel(r"Vertex index $j$")
    ax1.set_ylabel(r"Optimal weight $w_{*,j}$")
    ax1.set_xticks(xs)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    ax2.set_title(r"Resulting Green's diagonal $G_{jj}(w_*)$")
    ax2.set_xlabel(r"Vertex index $j$")
    ax2.set_ylabel(r"Diagonal value $G_{jj}(w_*)$")
    ax2.set_xticks(xs)
    ax2.set_ylim(0.50, 3.25)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_active_core_profiles.png", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_active_core_profiles.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Figure 2: Minimax envelope on P_8 and C_N vs budget M and cycle length N."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), dpi=300)

    N, alpha, beta = 8, 0.3, 1.2
    L = path_L(N, alpha, beta)
    Ms = np.geomspace(0.02, 10.0, 50)
    S_inf, S_unif, S_sup = [], [], []
    for M in Ms:
        _, s_i, _ = solve_path(N, alpha, beta, float(M))
        S_inf.append(s_i)
        S_unif.append(float(np.max(np.diag(np.linalg.inv(L + np.diag(np.full(N, M / N)))))))
        s1 = float(np.max(np.diag(np.linalg.inv(L + np.diag([M] + [0.0] * (N - 1))))))
        sN = float(np.max(np.diag(np.linalg.inv(L + np.diag([0.0] * (N - 1) + [M])))))
        S_sup.append(max(s1, sN))

    ax1.loglog(Ms, S_sup, color="#d62728", lw=2.0, label=r"Boundary-spike supremum $S_{\max}$")
    ax1.loglog(Ms, S_unif, color="#7f7f7f", ls="--", lw=1.6, label=r"Uniform budget $w_j = M/N$")
    ax1.loglog(Ms, S_inf, color="#1f77b4", lw=2.0, label=r"Active-core infimum $S_*$")
    ax1.fill_between(Ms, S_inf, S_sup, color="#1f77b4", alpha=0.10)
    ax1.set_title(r"Minimax envelope on $P_8$ ($\alpha=0.3, \beta=1.2$)")
    ax1.set_xlabel(r"Total vertex budget $M$")
    ax1.set_ylabel(r"Worst-case diagonal $S_8(w)$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95)

    Ns = np.arange(3, 21)
    M_c = 2.0
    C_inf, C_sup = [], []
    for Nc in Ns:
        h = math.acosh(1.0 + M_c / (2.0 * Nc))
        C_inf.append(1.0 / (math.tanh(Nc * h / 2.0) * 2.0 * math.sinh(h)))
        C_sup.append(1.0 / M_c + ((Nc * Nc) // 4) / Nc)

    ax2.plot(Ns, C_sup, "s-", color="#d62728", lw=1.8, ms=4.5,
             label=r"Spike supremum $1/M + \lfloor N^2/4 \rfloor / N$")
    ax2.plot(Ns, C_inf, "o-", color="#1f77b4", lw=1.8, ms=4.5,
             label=r"Uniform infimum $\coth(Nh/2)/(2\sinh h)$")
    ax2.fill_between(Ns, C_inf, C_sup, color="#1f77b4", alpha=0.10)
    ax2.set_title(r"Exact cycle minimax values on $C_N$ ($M = 2.0$)")
    ax2.set_xlabel(r"Cycle length $N$")
    ax2.set_ylabel(r"Worst-case diagonal $S_{C_N}(w)$")
    ax2.set_xticks(np.arange(3, 21, 3))
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_minimax_envelope_and_cycles.png", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig3_minimax_envelope_and_cycles.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Figure 3: O(N^-2) convergence of rescaled discrete minimax h S_N^* to continuum S_cont."""
    fig, ax = plt.subplots(figsize=(6.4, 4.2), dpi=300)

    Ns = np.array([20, 40, 80, 160, 320, 640])
    k_full = -1.0 + math.sqrt(1.0 + 10.0 + 2.0 + 2.0)
    S_full_cont = 1.0 / (2.0 * k_full)
    err_full = []
    for N in Ns:
        h = 1.0 / (N - 1)
        _, S, _ = solve_path(int(N), 2.0 * h, 2.0 * h, 10.0 * h)
        err_full.append(abs(h * S - S_full_cont))

    A_c = 1.0 + 0.2 + 0.2
    k_int = (2.0 + math.sqrt(4.0 + 4.0 * A_c * 2.0)) / (2.0 * A_c)
    S_int_cont = 1.0 / (2.0 * k_int)
    err_int = []
    for N in Ns:
        h = 1.0 / (N - 1)
        _, S, _ = solve_path(int(N), 5.0 * h, 5.0 * h, 2.0 * h)
        err_int.append(abs(h * S - S_int_cont))

    ax.loglog(Ns, err_full, "o-", color="#1f77b4", lw=1.9, ms=5.5,
              label=r"Full core ($\gamma_0=\gamma_1=2, M_{\mathrm{cont}}=10$)")
    ax.loglog(Ns, err_int, "s-", color="#2ca02c", lw=1.9, ms=5.5,
              label=r"Partial interior core ($\gamma_0=\gamma_1=5, M_{\mathrm{cont}}=2$)")
    ref = 0.25 * (Ns.astype(float) ** -2)
    ax.loglog(Ns, ref, "k--", lw=1.3, label=r"Reference slope $N^{-2}$")

    ax.set_xticks(Ns)
    ax.xaxis.set_major_formatter(mticker.ScalarFormatter())
    ax.xaxis.set_minor_formatter(mticker.NullFormatter())
    ax.minorticks_off()
    ax.set_title(r"Quadratic convergence to continuum Robin minimax")
    ax.set_xlabel(r"Path size $N$ (mesh $h = 1/(N-1)$)")
    ax.set_ylabel(r"Error $|h S_N^* - S_{\mathrm{cont}}^*|$")
    ax.legend(loc="lower left", frameon=True, framealpha=0.95)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_continuum_convergence.png", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_continuum_convergence.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in figures/")
