#!/usr/bin/env python3
"""
Adversarial Boundary-Hypothesis Scan (MT-425) for discrete-path-cycle-green-diagonal-minimax.
Tests edge cases of every Theorem/Corollary/Lemma hypothesis in the paper.
"""
import math
import numpy as np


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


def exact_solve(N, alpha, beta, M):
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
    raise RuntimeError("No core")


def main():
    print("Adversarial Boundary-Hypothesis Scan (MT-425)")
    print("============================================")

    # Edge 1: Minimal path N = 2 (no interior vertices, n <= 2)
    for (a, b, M) in [(0.1, 10.0, 0.2), (1.0, 1.0, 1.0), (0.01, 0.01, 1e-4)]:
        core, S, w = exact_solve(2, a, b, M)
        G = np.diag(np.linalg.inv(path_L(2, a, b) + np.diag(w)))
        assert np.max(G) <= S + 1e-12
        print(f"PASS Edge 1 (N=2 minimal): a={a}, b={b}, M={M} -> core={core}, S={S:.8f}")

    # Edge 2: Extreme asymmetry alpha << beta and alpha >> beta
    for (a, b, M) in [(1e-5, 100.0, 0.5), (100.0, 1e-5, 0.5), (1e-4, 1e-4, 1e-5)]:
        core, S, w = exact_solve(8, a, b, M)
        G = np.diag(np.linalg.inv(path_L(8, a, b) + np.diag(w)))
        rel_err = abs(np.max(G) - S) / max(1.0, S)
        assert rel_err < 1e-11, f"rel_err={rel_err}"
        print(f"PASS Edge 2 (extreme Robin): a={a}, b={b}, M={M} -> core={core}, S={S:.6f}, rel_err={rel_err:.2e}")

    # Edge 3: Simultaneous transition ties (alpha=beta=1, N=5, M=1/6 triple tie; N=6 small-M adjacent tie; endpoint tie)
    core, S, w = exact_solve(5, 1.0, 1.0, 1.0 / 6.0)
    G = np.diag(np.linalg.inv(path_L(5, 1.0, 1.0) + np.diag(w)))
    assert abs(np.max(G) - S) < 1e-12
    print(f"PASS Edge 3a (simultaneous triple tie N=5, M=1/6): core={core}, S={S:.8f}")

    core6, S6, w6 = exact_solve(6, 1.0, 1.0, 1e-4)
    G6 = np.diag(np.linalg.inv(path_L(6, 1.0, 1.0) + np.diag(w6)))
    assert core6 == (2, 3) and abs(np.max(G6) - S6) < 1e-12
    print(f"PASS Edge 3b (adjacent free tie N=6, M=1e-4): core={core6}, S={S6:.8f}")

    # Endpoint tie at N=2: a_0 = 1/3, b_1 = 1 => M + a_0 = b_1 at M = 2/3 (both [0,0] and [0,1] valid)
    core_e, Se, we = exact_solve(2, 1.0 / 3.0, 1.0, 2.0 / 3.0)
    Ge = np.diag(np.linalg.inv(path_L(2, 1.0 / 3.0, 1.0) + np.diag(we)))
    assert abs(np.max(Ge) - Se) < 1e-12
    print(f"PASS Edge 3c (endpoint tie N=2, a=1/3, b=1, M=2/3): core={core_e}, S={Se:.8f}")

    # Reflected endpoint tie at N=2: a_0 = 1, b_1 = 1/3 => M + b_1 = a_0 at M = 2/3 (both [1,1] and [0,1] valid)
    core_er, Ser, wer = exact_solve(2, 1.0, 1.0 / 3.0, 2.0 / 3.0)
    Ger = np.diag(np.linalg.inv(path_L(2, 1.0, 1.0 / 3.0) + np.diag(wer)))
    assert abs(np.max(Ger) - Ser) < 1e-12
    print(f"PASS Edge 3d (reflected tie N=2, a=1, b=1/3, M=2/3): core={core_er}, S={Ser:.8f}")

    # Edge 4: Large budget limit M -> infinity (full core [0, N-1], S ~ N/M)
    N, M = 10, 1e5
    core, S, w = exact_solve(N, 0.5, 2.0, M)
    assert core == (0, N - 1)
    assert abs(S * M / N - 1.0) < 1e-3
    print(f"PASS Edge 4 (M=1e5 saturation): core={core}, S*M/N={S*M/N:.6f}")

    # Edge 5: Theorem 1 spike argmax: interior vs loaded endpoint vs delta = N - 2 tie & delta = 2 - N tie
    L5 = path_L(5, 5.0, 5.0)
    G1 = np.diag(np.linalg.inv(L5 + np.diag([10.0, 0, 0, 0, 0])))
    argmax_j = int(np.argmax(G1))
    assert argmax_j == 2 and G1[2] > G1[4]
    print(f"PASS Edge 5a (Theorem 1 interior spike argmax): j={argmax_j+1}, G_33={G1[2]:.6f} > G_55={G1[4]:.6f}")

    L5b = path_L(5, 0.1, 1.0)
    G1b = np.diag(np.linalg.inv(L5b + np.diag([0.1, 0, 0, 0, 0])))
    assert int(np.argmax(G1b)) == 0
    print(f"PASS Edge 5b (Theorem 1 loaded-end spike argmax): j=1, G_11={G1b[0]:.6f} > G_55={G1b[4]:.6f}")

    # Spike threshold delta = N - 2 = 3 (G_44 == G_55) and delta = 2 - N = -3 (G_11 == G_22)
    L5_tie_hi = path_L(5, 1.0, 0.2) # M=1 => 1/(alpha+M) = 0.5, 1/beta = 5 => delta = 4.5 >= 3; use beta=1/(3.5)=2/7 => delta=3
    G_tie_hi = np.diag(np.linalg.inv(path_L(5, 1.0, 2.0 / 7.0) + np.diag([1.0, 0, 0, 0, 0])))
    assert abs(G_tie_hi[3] - G_tie_hi[4]) < 1e-12
    G_tie_lo = np.diag(np.linalg.inv(path_L(5, 0.1, 1.0 / 2.0) + np.diag([0.1, 0, 0, 0, 0]))) # 1/(alpha+M)=5, 1/beta=2 => delta=-3
    assert abs(G_tie_lo[0] - G_tie_lo[1]) < 1e-12
    print(f"PASS Edge 5c (Theorem 1 spike threshold ties delta=+-3): G_44=G_55={G_tie_hi[3]:.6f}, G_11=G_22={G_tie_lo[0]:.6f}")

    # Edge 6: Minimal cycle N = 3 (odd) and N = 4 (even)
    for N, M in [(3, 1.0), (4, 1.0), (3, 1e-4), (4, 1e4)]:
        L_c = np.zeros((N, N))
        for i in range(N):
            L_c[i, i] = 2.0
            L_c[i, (i + 1) % N] = -1.0
            L_c[i, (i - 1) % N] = -1.0
        G_sp = np.diag(np.linalg.inv(L_c + np.diag([M] + [0.0] * (N - 1))))
        S_max = 1.0 / M + ((N * N) // 4) / N
        rel_err = abs(np.max(G_sp) - S_max) / max(1.0, S_max)
        assert rel_err < 1e-11, f"rel_err={rel_err}"
        print(f"PASS Edge 6 (Cycle C_{N} M={M}): S_max={S_max:.8f}, rel_err={rel_err:.2e}")

    print("STATUS: PASS (all 6 boundary-hypothesis scans satisfied)")


if __name__ == "__main__":
    main()
