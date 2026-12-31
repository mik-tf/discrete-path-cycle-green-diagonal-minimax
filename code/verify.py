#!/usr/bin/env python3
"""
High-precision verification (50-digit mpmath + NumPy, zero SciPy) for:
  1. Theorem 1: Exact boundary vertex-spike supremum on P_N (with interior vs boundary argmax).
  2. Theorem 2: Unique active-core infimum, singleton regime, partition uniqueness, and O(N^-2)
     convergence to the continuum Robin minimax constant.
  3. Theorem 3: Exact closed-form infimum and supremum on the cycle C_N (N >= 3).
  4. Randomized simplex adversary sweeps verifying S_* <= S_N(w) <= S_max with 0 violations.
"""
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def path_laplacian_np(N, alpha, beta):
    L = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        if i > 0:
            L[i, i] += 1.0
            L[i, i - 1] = -1.0
        if i < N - 1:
            L[i, i] += 1.0
            L[i, i + 1] = -1.0
    L[0, 0] += float(alpha)
    L[N - 1, N - 1] += float(beta)
    return L


def path_laplacian_mp(N, alpha, beta):
    L = mp.zeros(N, N)
    for i in range(N):
        if i > 0:
            L[i, i] += 1
            L[i, i - 1] = -1
        if i < N - 1:
            L[i, i] += 1
            L[i, i + 1] = -1
    L[0, 0] += mp.mpf(alpha)
    L[N - 1, N - 1] += mp.mpf(beta)
    return L


def cycle_laplacian_np(N):
    L = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        L[i, i] = 2.0
        L[i, (i + 1) % N] = -1.0
        L[i, (i - 1) % N] = -1.0
    return L


def solve_active_core_mp(N, alpha, beta, M):
    alpha = mp.mpf(alpha)
    beta = mp.mpf(beta)
    M = mp.mpf(M)
    a_arr = [1 / (1 / alpha + i) for i in range(N)]
    b_arr = [1 / (1 / beta + (N - 1 - i)) for i in range(N)]
    eps = mp.mpf("1e-40")

    # Check singletons (0-indexed)
    for i in range(N):
        ok = True
        if i > 0 and M + b_arr[i] > a_arr[i - 1] + eps:
            ok = False
        if i < N - 1 and M + a_arr[i] > b_arr[i + 1] + eps:
            ok = False
        if ok:
            w = [mp.mpf(0)] * N
            w[i] = M
            S = 1 / (M + a_arr[i] + b_arr[i])
            return ("singleton", i, i, S, w, mp.mpf(0))

    # Check multi-site cores [l, r] with n = r - l + 1 >= 2
    for l in range(N):
        for r in range(l + 1, N):
            n = r - l + 1
            a = a_arr[l]
            b = b_arr[r]
            B = M + a + b
            t = (B - 2 + mp.sqrt((2 - B) ** 2 + 4 * n * B)) / (2 * n)
            if t < max(a, b) - eps:
                continue
            if l > 0 and t > a_arr[l - 1] + eps:
                continue
            if r < N - 1 and t > b_arr[r + 1] + eps:
                continue
            S = (1 + t) / (t * (2 + t))
            w = [mp.mpf(0)] * N
            w[l] = t - a
            w[r] = t - b
            for j in range(l + 1, r):
                w[j] = t ** 2 / (1 + t)
            return ("multi", l, r, S, w, t)

    raise RuntimeError(f"No feasible active core for N={N}, alpha={alpha}, beta={beta}, M={M}")


def verify_path_regimes():
    print("=== 1. Exact Closed-Form Path Active-Core & Boundary Supremum (50-digit mpmath + float64) ===")
    cases = [
        (2, "0.2", "2.0", "0.5"),
        (2, "1.0", "1.0", "1.0"),
        (5, "1.0", "1.0", "0.125"),
        (5, "1.0", "1.0", "0.5"),
        (8, "0.3", "1.2", "0.05"),
        (8, "0.3", "1.2", "3.0"),
        (10, "2.0", "2.0", "4.0"),
        (12, "0.5", "0.5", "2.0"),
        (15, "0.1", "3.0", "0.8"),
    ]
    rng = np.random.default_rng(20261230)
    for N, alpha_s, beta_s, M_s in cases:
        kind, l, r, S_mp, w_mp, t_mp = solve_active_core_mp(N, alpha_s, beta_s, M_s)
        L_mp = path_laplacian_mp(N, alpha_s, beta_s)
        A_mp = L_mp + mp.diag(w_mp)
        G_mp = A_mp ** -1
        diag_mp = [G_mp[j, j] for j in range(N)]
        max_err_mp = max(abs(diag_mp[j] - S_mp) for j in range(l, r + 1))
        wing_excess_mp = max([diag_mp[j] - S_mp for j in range(N) if j < l or j > r] + [mp.mpf(0)])
        budget_err_mp = abs(sum(w_mp) - mp.mpf(M_s))
        assert max_err_mp < mp.mpf("1e-44"), f"50-digit plateau mismatch: {max_err_mp}"
        assert wing_excess_mp <= mp.mpf("1e-44"), f"50-digit wing excess: {wing_excess_mp}"
        assert budget_err_mp < mp.mpf("1e-45"), f"50-digit budget error: {budget_err_mp}"

        # Float64 matrix inverse check
        L_np = path_laplacian_np(N, float(alpha_s), float(beta_s))
        w_np = np.array([float(x) for x in w_mp])
        G_np = np.linalg.inv(L_np + np.diag(w_np))
        S_np = float(S_mp)
        err_np = float(np.max(np.abs(np.diag(G_np)[l : r + 1] - S_np)))
        assert err_np <= 5e-15, f"float64 error {err_np}"

        # Theorem 1: Vertex spikes vs boundary vertex spikes & random simplex adversaries
        M_f = float(M_s)
        spike_S = []
        for i in range(N):
            w_sp = np.zeros(N)
            w_sp[i] = M_f
            spike_S.append(float(np.max(np.diag(np.linalg.inv(L_np + np.diag(w_sp))))))
        S_bndry = max(spike_S[0], spike_S[-1])
        assert abs(max(spike_S) - S_bndry) < 1e-14
        if N >= 3:
            assert max(spike_S[1:-1]) < S_bndry - 1e-12

        # 500 random simplex samples per case
        for _ in range(500):
            w_rand = rng.dirichlet(np.ones(N)) * M_f
            S_rand = float(np.max(np.diag(np.linalg.inv(L_np + np.diag(w_rand)))))
            assert S_np - 1e-13 <= S_rand <= S_bndry + 1e-13

        print(
            f"  P_{N:<2d} (a={alpha_s}, b={beta_s}, M={M_s:5s}) -> {kind:9s} [{l:2d},{r:2d}] "
            f"S_inf={float(S_mp):.10f} S_sup={S_bndry:.10f} "
            f"err50={mp.nstr(max_err_mp, 2)} err64<=5e-15"
        )


def verify_partition_coverage():
    print("\n=== 2. Partition Uniqueness Sweep (500 random triples + explicit boundary ties) ===")
    rng = np.random.default_rng(777)
    # Include deterministic boundary ties so multi-core comparisons are explicitly exercised alongside 500 random triples
    cases = [
        (5, 1.0, 1.0, 1.0 / 6.0),       # 4-way simultaneous tie at P_5 singleton threshold
        (2, 1.0 / 3.0, 1.0, 2.0 / 3.0), # P_2 left-singleton to full-core tie
        (2, 1.0, 1.0 / 3.0, 2.0 / 3.0), # P_2 right-singleton to full-core tie
        (6, 1.0, 1.0, 1.0 / 3.0),       # 4-way simultaneous tie at P_6 [2,3]->[1,4] threshold
    ]
    for _ in range(500):
        N = int(rng.integers(2, 16))
        alpha = float(np.exp(rng.uniform(-3.0, 2.5)))
        beta = float(np.exp(rng.uniform(-3.0, 2.5)))
        M = float(np.exp(rng.uniform(-4.0, 3.0)))
        cases.append((N, alpha, beta, M))
    multi_core_trials = 0
    for trial, (N, alpha, beta, M) in enumerate(cases):
        a_arr = [1.0 / (1.0 / alpha + i) for i in range(N)]
        b_arr = [1.0 / (1.0 / beta + (N - 1 - i)) for i in range(N)]
        feasible = []
        for i in range(N):
            ok = True
            if i > 0 and M + b_arr[i] > a_arr[i - 1] + 1e-12:
                ok = False
            if i < N - 1 and M + a_arr[i] > b_arr[i + 1] + 1e-12:
                ok = False
            if ok:
                feasible.append((i, i))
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
                feasible.append((l, r))
        assert len(feasible) >= 1, f"No core at trial {trial}"
        if len(feasible) > 1:
            multi_core_trials += 1
        # Verify uniqueness across all feasible cores (at boundary ties, all yield identical S and w)
        vals = []
        for l_c, r_c in feasible:
            if l_c == r_c:
                S_c = 1.0 / (M + a_arr[l_c] + b_arr[l_c])
                w_c = np.zeros(N)
                w_c[l_c] = M
            else:
                n_c = r_c - l_c + 1
                B_c = M + a_arr[l_c] + b_arr[r_c]
                t_c = (B_c - 2.0 + math.sqrt((2.0 - B_c) ** 2 + 4.0 * n_c * B_c)) / (2.0 * n_c)
                S_c = (1.0 + t_c) / (t_c * (2.0 + t_c))
                w_c = np.zeros(N)
                w_c[l_c] = t_c - a_arr[l_c]
                w_c[r_c] = t_c - b_arr[r_c]
                for j_c in range(l_c + 1, r_c):
                    w_c[j_c] = t_c ** 2 / (1.0 + t_c)
            vals.append((S_c, w_c))
        S0, w0 = vals[0]
        for S_c, w_c in vals[1:]:
            assert abs(S_c - S0) < 1e-10 and np.max(np.abs(w_c - w0)) < 1e-10
    assert multi_core_trials >= 4
    print(f"  500 random + 4 deterministic tie trials partitioned cleanly ({multi_core_trials} multi-core ties matched).")


def verify_cycles():
    print("\n=== 3. Cycle C_N Minimax Verification (N = 3..20, 50-digit + adversaries) ===")
    rng = np.random.default_rng(999)
    for N in range(3, 21):
        M_s = f"{0.5 + 0.37 * (N % 5):.4f}"
        M = mp.mpf(M_s)
        m_site = M / N
        h = mp.acosh(1 + m_site / 2)
        S_inf_mp = mp.coth(N * h / 2) / (2 * mp.sinh(h))
        S_max_mp = 1 / M + mp.mpf((N * N) // 4) / N

        # Cross-check against DFT sum
        S_dft = sum(1 / (m_site + 2 - 2 * mp.cos(2 * mp.pi * k / N)) for k in range(N)) / N
        assert abs(S_inf_mp - S_dft) < mp.mpf("1e-45")

        # Cross-check against matrix inverse in float64
        L_c = cycle_laplacian_np(N)
        M_f = float(M)
        G_unif = np.linalg.inv(L_c + (M_f / N) * np.eye(N))
        w_sp = np.zeros(N)
        w_sp[0] = M_f
        G_sp = np.linalg.inv(L_c + np.diag(w_sp))
        err_inf = float(np.max(np.abs(np.diag(G_unif) - float(S_inf_mp))))
        err_max = abs(float(np.max(np.diag(G_sp))) - float(S_max_mp))
        assert err_inf < 1e-13 and err_max < 1e-13

        for _ in range(100):
            w_r = rng.dirichlet(np.ones(N)) * M_f
            S_r = float(np.max(np.diag(np.linalg.inv(L_c + np.diag(w_r)))))
            assert float(S_inf_mp) - 1e-13 <= S_r <= float(S_max_mp) + 1e-13

        if N in (3, 4, 7, 10, 15, 20):
            print(
                f"  C_{N:<2d} (M={M_s}) -> S_inf={float(S_inf_mp):.10f} (err<1e-13), "
                f"S_max={float(S_max_mp):.10f} (err<1e-13)"
            )


def continuum_robin_minimax(g0, g1, Mc):
    """Exact continuum Robin minimax on [0,1] with boundary constants g0, g1 > 0 and budget Mc > 0."""
    # Check full core [0,1]: 2k + k^2 = Mc + g0 + g1 => k = -1 + sqrt(1 + Mc + g0 + g1)
    k_full = -1.0 + math.sqrt(1.0 + Mc + g0 + g1)
    if k_full >= max(g0, g1):
        return 1.0 / (2.0 * k_full), (0.0, 1.0)
    # Check singleton at boundary 0 or 1: b(0) = 1/(1 + 1/g1), a(1) = 1/(1 + 1/g0)
    b0 = 1.0 / (1.0 + 1.0 / g1)
    a1 = 1.0 / (1.0 + 1.0 / g0)
    if g0 <= b0 and Mc + g0 <= b0:
        return 1.0 / (Mc + g0 + b0), (0.0, 0.0)
    if g1 <= a1 and Mc + g1 <= a1:
        return 1.0 / (Mc + g1 + a1), (1.0, 1.0)
    # Left-anchored [0, x_r]
    if g0 < g1:
        k_left = math.sqrt((Mc + g0) / (1.0 + 1.0 / g1))
        xr = 1.0 + 1.0 / g1 - 1.0 / k_left
        if xr > 0.0 and xr < 1.0 and k_left >= g0 and k_left <= g1:
            return 1.0 / (2.0 * k_left), (0.0, xr)
    if g1 < g0:
        k_right = math.sqrt((Mc + g1) / (1.0 + 1.0 / g0))
        xl = 1.0 / k_right - 1.0 / g0
        if xl > 0.0 and xl < 1.0 and k_right >= g1 and k_right <= g0:
            return 1.0 / (2.0 * k_right), (xl, 1.0)
    # Interior core [x_l, x_r]: a(x_l)=k, b(x_r)=k => l = 1 + 1/g0 + 1/g1 - 2/k, 2k + l k^2 = Mc + 2k => l k^2 = Mc
    # (1 + 1/g0 + 1/g1) k^2 - 2k - Mc = 0
    A_c = 1.0 + 1.0 / g0 + 1.0 / g1
    k_int = (2.0 + math.sqrt(4.0 + 4.0 * A_c * Mc)) / (2.0 * A_c)
    xl = 1.0 / k_int - 1.0 / g0
    xr = 1.0 + 1.0 / g1 - 1.0 / k_int
    return 1.0 / (2.0 * k_int), (xl, xr)


def verify_continuum_convergence():
    print("\n=== 4. O(N^-2) Continuum Convergence Verification ===")
    regimes = [
        ("Full core (g0=2, g1=2, Mc=10)", 2.0, 2.0, 10.0),
        ("Left-anchored (g0=0.8, g1=6.0, Mc=4.0)", 0.8, 6.0, 4.0),
        ("Interior core (g0=5.0, g1=5.0, Mc=2.0)", 5.0, 5.0, 2.0),
        ("Boundary singleton (g0=0.5, g1=5.0, Mc=0.2)", 0.5, 5.0, 0.2),
    ]
    for name, g0, g1, Mc in regimes:
        S_cont, core_c = continuum_robin_minimax(g0, g1, Mc)
        print(f"  {name}: S_cont={S_cont:.12f}, core={core_c}")
        max_c = 0.0
        for N in (20, 40, 80, 160, 320, 640):
            h = 1.0 / (N - 1)
            _, _, _, S_mp, _, _ = solve_active_core_mp(N, g0 * h, g1 * h, Mc * h)
            err = abs(h * float(S_mp) - S_cont)
            c_est = err * (N ** 2)
            if c_est > max_c:
                max_c = c_est
            print(f"    N={N:3d}: h*S={h*float(S_mp):.12f}, |err|={err:.3e}, |err|*N^2={c_est:.4f}")
        assert max_c < 0.5, f"Unexpectedly large O(N^-2) prefactor: {max_c}"


if __name__ == "__main__":
    verify_path_regimes()
    verify_partition_coverage()
    verify_cycles()
    verify_continuum_convergence()
    print("\nALL PYTHON VERIFICATIONS PASS")
