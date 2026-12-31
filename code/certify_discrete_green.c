/*
 * Zero-libm C99 Certifier for Discrete Path & Cycle Green's Diagonal Minimax
 *
 * Dual-layer certification:
 *   1. Exact int64_t/__int128 rational arithmetic for active-core feasibility
 *      sweeps, singleton thresholds, boundary ties, and cycle spike inverses.
 *   2. Directed-rounding IEEE-754 interval arithmetic (FE_DOWNWARD / FE_UPWARD)
 *      with zero-libm bisection sqrt and Riccati tridiagonal continuants for
 *      primal (G_jj <= S_*) and dual (F_k <= F_core) KKT optimality.
 *
 * Compile:
 *   gcc -std=c99 -O0 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin ...
 *   gcc -std=c99 -O2 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin ...
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 32

/* ---------- Exact Rational Arithmetic (int64_t with __int128 intermediates) ---------- */

typedef struct {
    int64_t num;
    int64_t den; /* always > 0 */
} Rat;

static __int128 i128_abs(__int128 x) { return x < 0 ? -x : x; }

static __int128 i128_gcd(__int128 a, __int128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        __int128 r = a % b;
        a = b;
        b = r;
    }
    return a == 0 ? 1 : a;
}

static Rat rat_norm(__int128 n, __int128 d) {
    if (d == 0) {
        fprintf(stderr, "FATAL: zero denominator in Rat\n");
        exit(2);
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n == 0) {
        Rat r = {0, 1};
        return r;
    }
    __int128 g = i128_gcd(n, d);
    n /= g;
    d /= g;
    if (n > (int64_t)INT64_MAX || n < (int64_t)INT64_MIN || d > (int64_t)INT64_MAX) {
        fprintf(stderr, "FATAL: int64_t overflow in rat_norm\n");
        exit(2);
    }
    Rat r = {(int64_t)n, (int64_t)d};
    return r;
}

static Rat rat_make(int64_t n, int64_t d) { return rat_norm((__int128)n, (__int128)d); }
static Rat rat_add(Rat a, Rat b) {
    return rat_norm((__int128)a.num * b.den + (__int128)b.num * a.den, (__int128)a.den * b.den);
}
static Rat rat_sub(Rat a, Rat b) {
    return rat_norm((__int128)a.num * b.den - (__int128)b.num * a.den, (__int128)a.den * b.den);
}
static Rat rat_mul(Rat a, Rat b) {
    return rat_norm((__int128)a.num * b.num, (__int128)a.den * b.den);
}
static Rat rat_div(Rat a, Rat b) {
    return rat_norm((__int128)a.num * b.den, (__int128)a.den * b.num);
}
static int rat_cmp(Rat a, Rat b) {
    __int128 lhs = (__int128)a.num * b.den;
    __int128 rhs = (__int128)b.num * a.den;
    if (lhs < rhs) return -1;
    if (lhs > rhs) return 1;
    return 0;
}
static Rat rat_max(Rat a, Rat b) { return rat_cmp(a, b) >= 0 ? a : b; }

/* ---------- Outward-Rounded IEEE-754 Interval Arithmetic (zero-libm MXCSR) ---------- */

#define MXCSR_RC_MASK 0x6000u
#define MXCSR_RC_NEAR 0x0000u
#define MXCSR_RC_DOWN 0x2000u
#define MXCSR_RC_UP   0x4000u

static uint32_t get_mxcsr(void) {
    uint32_t csr = 0;
    __asm__ __volatile__("stmxcsr %0" : "=m"(csr));
    return csr;
}

static void set_mxcsr_rc(uint32_t rc_bits) {
    uint32_t csr = (get_mxcsr() & ~MXCSR_RC_MASK) | rc_bits;
    __asm__ __volatile__("ldmxcsr %0" : : "m"(csr) : "memory");
}

typedef struct {
    double lo;
    double hi;
} Iv;

static double dn_add(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_DOWN);
    res = va + vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double up_add(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_UP);
    res = va + vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double dn_sub(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_DOWN);
    res = va - vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double up_sub(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_UP);
    res = va - vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double dn_mul(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_DOWN);
    res = va * vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double up_mul(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_UP);
    res = va * vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double dn_div(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_DOWN);
    res = va / vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}
static double up_div(double a, double b) {
    volatile double va = a, vb = b, res;
    set_mxcsr_rc(MXCSR_RC_UP);
    res = va / vb;
    set_mxcsr_rc(MXCSR_RC_NEAR);
    return res;
}

static Iv iv_pt(double x) {
    Iv r = {x, x};
    return r;
}
static Iv iv_from_rat(Rat q) {
    const int64_t EXACT_MAX = 9007199254740992LL; /* 2^53 */
    if (q.num > EXACT_MAX || q.num < -EXACT_MAX || q.den > EXACT_MAX) {
        fprintf(stderr, "FATAL: Rat exceeds exact double range (2^53)\n");
        exit(2);
    }
    Iv r;
    r.lo = dn_div((double)q.num, (double)q.den);
    r.hi = up_div((double)q.num, (double)q.den);
    return r;
}
static Iv iv_add(Iv a, Iv b) {
    Iv r = {dn_add(a.lo, b.lo), up_add(a.hi, b.hi)};
    return r;
}
static Iv iv_sub(Iv a, Iv b) {
    Iv r = {dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo)};
    return r;
}
static Iv iv_mul(Iv a, Iv b) {
    double p1 = dn_mul(a.lo, b.lo), p2 = dn_mul(a.lo, b.hi);
    double p3 = dn_mul(a.hi, b.lo), p4 = dn_mul(a.hi, b.hi);
    double q1 = up_mul(a.lo, b.lo), q2 = up_mul(a.lo, b.hi);
    double q3 = up_mul(a.hi, b.lo), q4 = up_mul(a.hi, b.hi);
    double lo = p1 < p2 ? p1 : p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    double hi = q1 > q2 ? q1 : q2;
    if (q3 > hi) hi = q3;
    if (q4 > hi) hi = q4;
    Iv r = {lo, hi};
    return r;
}
static Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: interval division by zero\n");
        exit(2);
    }
    Iv inv;
    if (b.lo > 0.0) {
        inv.lo = dn_div(1.0, b.hi);
        inv.hi = up_div(1.0, b.lo);
    } else {
        inv.lo = dn_div(1.0, b.hi);
        inv.hi = up_div(1.0, b.lo);
    }
    return iv_mul(a, inv);
}

/* Zero-libm rigorous outward-rounded sqrt via bisection */
static double sqrt_lo(double x) {
    if (x <= 0.0) return 0.0;
    double lo = 0.0;
    double hi = x >= 1.0 ? x : 1.0;
    for (int it = 0; it < 64; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mid == lo || mid == hi) break;
        if (up_mul(mid, mid) <= x) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}
static double sqrt_hi(double x) {
    if (x <= 0.0) return 0.0;
    double lo = 0.0;
    double hi = x >= 1.0 ? x : 1.0;
    for (int it = 0; it < 64; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mid == lo || mid == hi) break;
        if (dn_mul(mid, mid) >= x) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    return hi;
}
static Iv iv_sqrt(Iv x) {
    Iv r = {sqrt_lo(x.lo), sqrt_hi(x.hi)};
    return r;
}

static int iv_overlap(Iv a, Iv b) { return a.lo <= b.hi && b.lo <= a.hi; }
static double iv_width(Iv a) { return a.hi - a.lo; }

/* ---------- Path Wing Conductances & Exact Core Sweep ---------- */

static void compute_wings(int N, Rat alpha, Rat beta, Rat a_arr[], Rat b_arr[]) {
    Rat inv_a = rat_div(rat_make(1, 1), alpha);
    Rat inv_b = rat_div(rat_make(1, 1), beta);
    for (int i = 0; i < N; ++i) {
        a_arr[i] = rat_div(rat_make(1, 1), rat_add(inv_a, rat_make(i, 1)));
        b_arr[i] = rat_div(rat_make(1, 1), rat_add(inv_b, rat_make(N - 1 - i, 1)));
    }
}

/* Quadratic P(x) = n*x^2 + (2 - B)*x - B */
static Rat eval_quad(int n, Rat B, Rat x) {
    Rat term1 = rat_mul(rat_make(n, 1), rat_mul(x, x));
    Rat term2 = rat_mul(rat_sub(rat_make(2, 1), B), x);
    return rat_sub(rat_add(term1, term2), B);
}

static int is_core_feasible_exact(int N, Rat alpha, Rat beta, Rat M, int l, int r) {
    if (l < 0 || r >= N || l > r) return 0;
    Rat a_arr[MAXN], b_arr[MAXN];
    compute_wings(N, alpha, beta, a_arr, b_arr);
    if (l == r) {
        int i = l;
        if (i > 0) {
            Rat lhs = rat_add(M, b_arr[i]);
            if (rat_cmp(lhs, a_arr[i - 1]) > 0) return 0;
        }
        if (i < N - 1) {
            Rat lhs = rat_add(M, a_arr[i]);
            if (rat_cmp(lhs, b_arr[i + 1]) > 0) return 0;
        }
        return 1;
    }
    int n = r - l + 1;
    Rat B = rat_add(M, rat_add(a_arr[l], b_arr[r]));
    Rat mx = rat_max(a_arr[l], b_arr[r]);
    if (rat_cmp(eval_quad(n, B, mx), rat_make(0, 1)) > 0) return 0;
    if (l > 0 && rat_cmp(eval_quad(n, B, a_arr[l - 1]), rat_make(0, 1)) < 0) return 0;
    if (r < N - 1 && rat_cmp(eval_quad(n, B, b_arr[r + 1]), rat_make(0, 1)) < 0) return 0;
    return 1;
}

/* Verify primal G_jj <= S_* and dual F_k <= F_core for a candidate core [l, r] and weight vector w */
static int verify_core_candidate(
    const char *label, int N, Rat alpha, Rat beta, Rat M,
    int l, int r, const Iv w_in[], Iv S_pred, Iv t_iv, int is_tie_boundary, int verbose
) {
    const double MAX_WIDTH = 1e-11;
    if (!is_core_feasible_exact(N, alpha, beta, M, l, r)) {
        if (verbose) fprintf(stderr, "[REJECT %s] Core [%d,%d] fails exact feasibility\n", label, l, r);
        return 1;
    }
    if (iv_width(S_pred) > MAX_WIDTH) {
        if (verbose) fprintf(stderr, "[REJECT %s] S_pred enclosure too wide (%a)\n", label, iv_width(S_pred));
        return 10;
    }
    /* Budget sum check */
    Iv wsum = iv_pt(0.0);
    for (int i = 0; i < N; ++i) {
        if (w_in[i].hi < 0.0) {
            if (verbose) fprintf(stderr, "[REJECT %s] Negative weight w[%d]\n", label, i);
            return 2;
        }
        wsum = iv_add(wsum, w_in[i]);
    }
    Iv M_iv = iv_from_rat(M);
    if (!iv_overlap(wsum, M_iv) || iv_width(wsum) > MAX_WIDTH) {
        if (verbose) fprintf(stderr, "[REJECT %s] Budget mismatch: wsum=[%a,%a] M=[%a,%a]\n",
                             label, wsum.lo, wsum.hi, M_iv.lo, M_iv.hi);
        return 3;
    }

    /* Build diagonal d[j] of L + diag(w) */
    Iv d[MAXN];
    Iv a_iv = iv_from_rat(alpha);
    Iv b_iv = iv_from_rat(beta);
    for (int i = 0; i < N; ++i) {
        Iv base = iv_pt(2.0);
        if (i == 0 && i == N - 1) {
            base = iv_add(a_iv, b_iv);
        } else if (i == 0) {
            base = iv_add(iv_pt(1.0), a_iv);
        } else if (i == N - 1) {
            base = iv_add(iv_pt(1.0), b_iv);
        }
        d[i] = iv_add(base, w_in[i]);
    }

    /* Forward & backward Riccati continuants */
    Iv u[MAXN], v[MAXN];
    u[0] = d[0];
    for (int i = 1; i < N; ++i) {
        u[i] = iv_sub(d[i], iv_div(iv_pt(1.0), u[i - 1]));
        if (u[i].lo <= 0.0) return 4;
    }
    v[N - 1] = d[N - 1];
    for (int i = N - 2; i >= 0; --i) {
        v[i] = iv_sub(d[i], iv_div(iv_pt(1.0), v[i + 1]));
        if (v[i].lo <= 0.0) return 4;
    }

    Iv G[MAXN][MAXN];
    for (int j = 0; j < N; ++j) {
        Iv denom = iv_sub(iv_add(u[j], v[j]), d[j]);
        G[j][j] = iv_div(iv_pt(1.0), denom);
        if (iv_width(G[j][j]) > MAX_WIDTH) {
            if (verbose) fprintf(stderr, "[REJECT %s] G[%d][%d] enclosure too wide\n", label, j, j);
            return 10;
        }
    }
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            Iv prod = G[j][j];
            for (int m = i; m < j; ++m) {
                prod = iv_div(prod, u[m]);
            }
            G[i][j] = prod;
            G[j][i] = prod;
        }
    }

    /* Matrix inverse entrywise residual ||(L + diag(w)) G - I||_max */
    double max_entry_res = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int k = 0; k < N; ++k) {
            Iv acc = iv_mul(d[i], G[i][k]);
            if (i > 0) acc = iv_sub(acc, G[i - 1][k]);
            if (i + 1 < N) acc = iv_sub(acc, G[i + 1][k]);
            Iv target = iv_pt(i == k ? 1.0 : 0.0);
            Iv diff = iv_sub(acc, target);
            if (!iv_overlap(acc, target) || iv_width(acc) > MAX_WIDTH) {
                if (verbose) fprintf(stderr, "[REJECT %s] Inverse residual non-zero or wide at (%d,%d)\n", label, i, k);
                return 5;
            }
            double mag = diff.hi > -diff.lo ? diff.hi : -diff.lo;
            if (mag > max_entry_res) max_entry_res = mag;
        }
    }

    /* Primal optimality: G[j][j] encloses S_pred on [l, r]; strict G[j][j].hi < S_pred.lo outside,
       with exact tie exemption ONLY for genuinely tied immediate neighbors (j == l - 1 or j == r + 1). */
    Rat a_chk[MAXN], b_chk[MAXN];
    if (is_tie_boundary) compute_wings(N, alpha, beta, a_chk, b_chk);
    for (int j = 0; j < N; ++j) {
        if (j >= l && j <= r) {
            if (!iv_overlap(G[j][j], S_pred)) {
                if (verbose) fprintf(stderr, "[REJECT %s] Primal plateau fails at j=%d: G=[%a,%a], S=[%a,%a]\n",
                                     label, j, G[j][j].lo, G[j][j].hi, S_pred.lo, S_pred.hi);
                return 6;
            }
        } else {
            int adj_tied = 0;
            if (is_tie_boundary) {
                if (l == r) {
                    if (j == l - 1 && rat_cmp(rat_add(M, b_chk[l]), a_chk[l - 1]) == 0) adj_tied = 1;
                    if (j == r + 1 && rat_cmp(rat_add(M, a_chk[l]), b_chk[r + 1]) == 0) adj_tied = 1;
                } else {
                    Rat B_chk = rat_add(M, rat_add(a_chk[l], b_chk[r]));
                    int n_chk = r - l + 1;
                    if (j == l - 1 && rat_cmp(eval_quad(n_chk, B_chk, a_chk[l - 1]), rat_make(0, 1)) == 0) adj_tied = 1;
                    if (j == r + 1 && rat_cmp(eval_quad(n_chk, B_chk, b_chk[r + 1]), rat_make(0, 1)) == 0) adj_tied = 1;
                }
            }
            if (adj_tied) {
                if (G[j][j].lo > S_pred.hi) return 7;
            } else {
                if (!(G[j][j].hi < S_pred.lo)) {
                    if (verbose) fprintf(stderr, "[REJECT %s] Primal wing not strictly certified < S_* at j=%d\n", label, j);
                    return 7;
                }
            }
        }
    }

    /* Dual optimality: nu on [l, r] and F[k] = sum_i nu[i] * G[i][k]^2; F[k] < F_core strictly outside [l,r] always */
    Iv nu[MAXN];
    Iv nu_sum = iv_pt(0.0);
    if (l == r) {
        for (int i = 0; i < N; ++i) nu[i] = iv_pt(i == l ? 1.0 : 0.0);
        nu_sum = iv_pt(1.0);
    } else {
        Iv op = iv_add(iv_pt(1.0), t_iv);
        Iv q = iv_div(iv_pt(1.0), iv_mul(op, op));
        Iv omq = iv_sub(iv_pt(1.0), q);
        for (int i = 0; i < N; ++i) {
            if (i < l || i > r) {
                nu[i] = iv_pt(0.0);
            } else if (i == l || i == r) {
                nu[i] = iv_pt(1.0);
            } else {
                nu[i] = omq;
            }
            nu_sum = iv_add(nu_sum, nu[i]);
        }
        for (int i = l; i <= r; ++i) {
            nu[i] = iv_div(nu[i], nu_sum);
        }
    }

    Iv F[MAXN];
    for (int k = 0; k < N; ++k) {
        Iv acc = iv_pt(0.0);
        for (int i = l; i <= r; ++i) {
            acc = iv_add(acc, iv_mul(nu[i], iv_mul(G[i][k], G[i][k])));
        }
        F[k] = acc;
        if (iv_width(F[k]) > MAX_WIDTH) {
            if (verbose) fprintf(stderr, "[REJECT %s] F[%d] enclosure too wide\n", label, k);
            return 10;
        }
    }

    Iv F_core = F[l];
    for (int k = 0; k < N; ++k) {
        if (k >= l && k <= r) {
            if (!iv_overlap(F[k], F_core)) {
                if (verbose) fprintf(stderr, "[REJECT %s] Dual plateau fails at k=%d\n", label, k);
                return 8;
            }
        } else {
            if (!(F[k].hi < F_core.lo)) {
                if (verbose) fprintf(stderr, "[REJECT %s] Dual wing not strictly certified < F_core at k=%d\n", label, k);
                return 9;
            }
        }
    }

    if (verbose) {
        printf("PASS %-24s N=%2d core=[%d,%d] S=[%a,%a] max_entry_res=%a\n",
               label, N, l, r, S_pred.lo, S_pred.hi, max_entry_res);
    }
    return 0;
}

static void build_optimal_core_data(
    int N, Rat alpha, Rat beta, Rat M, int l, int r,
    Iv w_out[], Iv *S_out, Iv *t_out
) {
    Rat a_arr[MAXN], b_arr[MAXN];
    compute_wings(N, alpha, beta, a_arr, b_arr);
    for (int i = 0; i < N; ++i) w_out[i] = iv_pt(0.0);
    if (l == r) {
        Rat T = rat_add(M, rat_add(a_arr[l], b_arr[l]));
        w_out[l] = iv_from_rat(M);
        *S_out = iv_from_rat(rat_div(rat_make(1, 1), T));
        *t_out = iv_pt(0.0);
        return;
    }
    int n = r - l + 1;
    Rat B_r = rat_add(M, rat_add(a_arr[l], b_arr[r]));
    Iv B = iv_from_rat(B_r);
    Iv two_m_B = iv_sub(iv_pt(2.0), B);
    Iv disc = iv_add(iv_mul(two_m_B, two_m_B), iv_mul(iv_pt(4.0 * n), B));
    Iv sq = iv_sqrt(disc);
    Iv t = iv_div(iv_add(iv_sub(B, iv_pt(2.0)), sq), iv_pt(2.0 * n));
    Iv op = iv_add(iv_pt(1.0), t);
    Iv S = iv_div(op, iv_mul(t, iv_add(iv_pt(2.0), t)));
    Iv w_in = iv_div(iv_mul(t, t), op);
    w_out[l] = iv_sub(t, iv_from_rat(a_arr[l]));
    w_out[r] = iv_sub(t, iv_from_rat(b_arr[r]));
    for (int j = l + 1; j < r; ++j) w_out[j] = w_in;
    *S_out = S;
    *t_out = t;
}

static int certify_path_case(const char *label, int N, Rat alpha, Rat beta, Rat M, int expected_l, int expected_r) {
    int found_l = -1, found_r = -1, count = 0;
    for (int l = 0; l < N; ++l) {
        for (int r = l; r < N; ++r) {
            if (is_core_feasible_exact(N, alpha, beta, M, l, r)) {
                if (count == 0) {
                    found_l = l;
                    found_r = r;
                }
                count++;
            }
        }
    }
    if (count == 0) {
        fprintf(stderr, "FAIL %s: no feasible core found\n", label);
        return 1;
    }
    if (found_l != expected_l || found_r != expected_r) {
        fprintf(stderr, "FAIL %s: expected core [%d,%d], found [%d,%d] (count=%d)\n",
                label, expected_l, expected_r, found_l, found_r, count);
        return 1;
    }
    Iv w[MAXN], S, t;
    build_optimal_core_data(N, alpha, beta, M, found_l, found_r, w, &S, &t);
    return verify_core_candidate(label, N, alpha, beta, M, found_l, found_r, w, S, t, count > 1, 1);
}

/* ---------- Exact Rational Cycle C_N Verification ---------- */

static int certify_cycle_case(const char *label, int N, Rat M) {
    /* 1. Exact rational check of single-site spike M e_0: (L_{C_N} + M e_0 e_0^T) u = e_j */
    Rat S_max_pred = rat_add(rat_div(rat_make(1, 1), M), rat_make((int64_t)(N * N / 4), N));
    Rat S_max_obs = rat_make(0, 1);
    for (int j = 0; j < N; ++j) {
        Rat u[MAXN];
        for (int k = 0; k < N; ++k) {
            int mn = j < k ? j : k;
            int mx = j > k ? j : k;
            Rat path_res = rat_make((int64_t)mn * (N - mx), N);
            u[k] = rat_add(rat_div(rat_make(1, 1), M), path_res);
        }
        for (int i = 0; i < N; ++i) {
            int ip = (i + 1) % N;
            int im = (i + N - 1) % N;
            Rat lhs = rat_sub(rat_sub(rat_mul(rat_make(2, 1), u[i]), u[ip]), u[im]);
            if (i == 0) lhs = rat_add(lhs, rat_mul(M, u[0]));
            Rat target = rat_make(i == j ? 1 : 0, 1);
            if (rat_cmp(lhs, target) != 0) {
                fprintf(stderr, "FAIL %s: cycle spike inverse mismatch at j=%d, i=%d\n", label, j, i);
                return 1;
            }
        }
        if (rat_cmp(u[j], S_max_obs) > 0) S_max_obs = u[j];
    }
    if (rat_cmp(S_max_obs, S_max_pred) != 0) {
        fprintf(stderr, "FAIL %s: cycle S_max mismatch\n", label);
        return 1;
    }

    /* 2. Interval check of uniform cycle w_j = M/N and exact r = 1/(1+t) periodized Green formula */
    Iv m_site = iv_from_rat(rat_div(M, rat_make(N, 1)));
    Iv disc = iv_add(iv_mul(m_site, m_site), iv_mul(iv_pt(4.0), m_site));
    Iv t = iv_div(iv_add(m_site, iv_sqrt(disc)), iv_pt(2.0));
    Iv r = iv_div(iv_pt(1.0), iv_add(iv_pt(1.0), t));
    Iv r_pow[MAXN + 1];
    r_pow[0] = iv_pt(1.0);
    for (int k = 1; k <= N; ++k) r_pow[k] = iv_mul(r_pow[k - 1], r);
    Iv denom = iv_mul(iv_sub(iv_pt(1.0), iv_mul(r, r)), iv_sub(iv_pt(1.0), r_pow[N]));
    Iv g[MAXN];
    for (int k = 0; k < N; ++k) {
        Iv num = iv_mul(r, iv_add(r_pow[k], r_pow[N - k]));
        g[k] = iv_div(num, denom);
        if (iv_width(g[k]) > 1e-11) {
            fprintf(stderr, "FAIL %s: cycle Green g[%d] enclosure too wide\n", label, k);
            return 1;
        }
    }
    Iv two_plus_m = iv_add(iv_pt(2.0), m_site);
    for (int k = 0; k < N; ++k) {
        int kp = (k + 1) % N;
        int km = (k + N - 1) % N;
        Iv lhs = iv_sub(iv_sub(iv_mul(two_plus_m, g[k]), g[kp]), g[km]);
        Iv target = iv_pt(k == 0 ? 1.0 : 0.0);
        if (!iv_overlap(lhs, target) || iv_width(lhs) > 1e-11) {
            fprintf(stderr, "FAIL %s: cycle uniform Green residual mismatch or wide at k=%d\n", label, k);
            return 1;
        }
    }
    printf("PASS %-24s N=%2d C_N S_inf=[%a,%a] S_max=%lld/%lld\n",
           label, N, g[0].lo, g[0].hi, (long long)S_max_pred.num, (long long)S_max_pred.den);
    return 0;
}

/* ---------- Paired Sabotage Selftest (MT-424) ---------- */

static int run_selftest(void) {
    printf("=== Paired Sabotage Selftest (MT-424) ===\n");
    int N = 8;
    Rat alpha = rat_make(3, 10), beta = rat_make(6, 5), M = rat_make(3, 1);
    Iv w[MAXN], S, t;
    build_optimal_core_data(N, alpha, beta, M, 0, 6, w, &S, &t);

    /* Unsabotaged control MUST pass */
    int rc_control = verify_core_candidate("control_P8_0_6", N, alpha, beta, M, 0, 6, w, S, t, 0, 1);
    if (rc_control != 0) {
        fprintf(stderr, "SELFTEST FAIL: unsabotaged control failed (rc=%d)\n", rc_control);
        return 1;
    }

    /* Sabotaged mutants MUST fail */
    Iv w_bad[MAXN], S_bad, t_bad;
    build_optimal_core_data(N, alpha, beta, M, 1, 6, w_bad, &S_bad, &t_bad);
    int rc_mut1 = verify_core_candidate("mutant_shrunk_1_6", N, alpha, beta, M, 1, 6, w_bad, S_bad, t_bad, 0, 0);
    if (rc_mut1 == 0) {
        fprintf(stderr, "SELFTEST FAIL: sabotaged mutant 1 (shrunk core [1,6]) unexpectedly passed!\n");
        return 1;
    }

    build_optimal_core_data(N, alpha, beta, M, 0, 7, w_bad, &S_bad, &t_bad);
    int rc_mut2 = verify_core_candidate("mutant_expanded_0_7", N, alpha, beta, M, 0, 7, w_bad, S_bad, t_bad, 0, 0);
    if (rc_mut2 == 0) {
        fprintf(stderr, "SELFTEST FAIL: sabotaged mutant 2 (expanded core [0,7]) unexpectedly passed!\n");
        return 1;
    }

    build_optimal_core_data(N, alpha, beta, M, 3, 3, w_bad, &S_bad, &t_bad);
    int rc_mut3 = verify_core_candidate("mutant_singleton_3", N, alpha, beta, M, 3, 3, w_bad, S_bad, t_bad, 0, 0);
    if (rc_mut3 == 0) {
        fprintf(stderr, "SELFTEST FAIL: sabotaged mutant 3 (wrong singleton) unexpectedly passed!\n");
        return 1;
    }

    /* Perturb optimal weight vector slightly while keeping same budget */
    Iv w_pert[MAXN];
    for (int i = 0; i < N; ++i) w_pert[i] = w[i];
    w_pert[0] = iv_add(w_pert[0], iv_pt(0.01));
    w_pert[1] = iv_sub(w_pert[1], iv_pt(0.01));
    int rc_mut4 = verify_core_candidate("mutant_perturbed_w", N, alpha, beta, M, 0, 6, w_pert, S, t, 0, 0);
    if (rc_mut4 == 0) {
        fprintf(stderr, "SELFTEST FAIL: sabotaged mutant 4 (perturbed weights) unexpectedly passed!\n");
        return 1;
    }

    /* Deliberately widened inconclusive enclosure MUST be rejected */
    Iv S_wide = {S.lo - 0.1, S.hi + 0.1};
    int rc_mut5 = verify_core_candidate("mutant_wide_enclosure", N, alpha, beta, M, 0, 6, w, S_wide, t, 0, 0);
    if (rc_mut5 == 0) {
        fprintf(stderr, "SELFTEST FAIL: sabotaged mutant 5 (widened enclosure) unexpectedly passed!\n");
        return 1;
    }

    printf("SELFTEST PASS: control=0, mutants=[%d, %d, %d, %d, %d] (all rejected)\n",
           rc_mut1, rc_mut2, rc_mut3, rc_mut4, rc_mut5);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }

    int failures = 0;
    failures += certify_path_case("P2_unequal_singleton", 2, rat_make(1, 5), rat_make(2, 1), rat_make(1, 2), 0, 0);
    failures += certify_path_case("P2_sym_multi",         2, rat_make(1, 1), rat_make(1, 1), rat_make(1, 1), 0, 1);
    failures += certify_path_case("P5_interior_core",     5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 2), 1, 3);
    failures += certify_path_case("P5_interior_single",   5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 8), 2, 2);
    failures += certify_path_case("P8_pilot_smallM",      8, rat_make(3, 10), rat_make(6, 5), rat_make(1, 20), 2, 3);
    failures += certify_path_case("P8_pilot_largeM",      8, rat_make(3, 10), rat_make(6, 5), rat_make(3, 1), 0, 6);
    failures += certify_path_case("P10_pilot_sym",       10, rat_make(2, 1), rat_make(2, 1), rat_make(4, 1), 1, 8);
    failures += certify_path_case("P12_pilot_full",      12, rat_make(1, 2), rat_make(1, 2), rat_make(2, 1), 0, 11);
    failures += certify_path_case("P12_asymmetric",      12, rat_make(1, 5), rat_make(4, 5), rat_make(3, 2), 0, 10);

    failures += certify_cycle_case("C3_unit",  3, rat_make(1, 1));
    failures += certify_cycle_case("C7_pilot", 7, rat_make(2, 1));
    failures += certify_cycle_case("C10_pilot", 10, rat_make(3, 1));
    failures += certify_cycle_case("C15_even", 15, rat_make(5, 2));
    failures += certify_cycle_case("C16_oddM", 16, rat_make(7, 3));

    if (failures != 0) {
        fprintf(stderr, "CERTIFICATION FAILED: %d failure(s)\n", failures);
        return 1;
    }

    /* Simultaneous boundary tie test: P_5(1, 1, M=1/6) where [2,2], [1,2], [2,3], [1,3] all tie */
    {
        int tie_cnt = 0;
        Iv w0[MAXN], S0, t0;
        build_optimal_core_data(5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 6), 2, 2, w0, &S0, &t0);
        for (int l = 0; l < 5; ++l) {
            for (int r = l; r < 5; ++r) {
                if (is_core_feasible_exact(5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 6), l, r)) {
                    Iv wk[MAXN], Sk, tk;
                    build_optimal_core_data(5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 6), l, r, wk, &Sk, &tk);
                    if (!iv_overlap(Sk, S0)) {
                        fprintf(stderr, "FAIL P5_triple_tie: S mismatch on [%d,%d]\n", l, r);
                        return 1;
                    }
                    if (verify_core_candidate("P5_triple_tie", 5, rat_make(1, 1), rat_make(1, 1), rat_make(1, 6),
                                              l, r, wk, Sk, tk, 1, 0) != 0) {
                        fprintf(stderr, "FAIL P5_triple_tie: verify failed on [%d,%d]\n", l, r);
                        return 1;
                    }
                    tie_cnt++;
                }
            }
        }
        if (tie_cnt != 4) {
            fprintf(stderr, "FAIL P5_triple_tie: expected 4 tied cores, got %d\n", tie_cnt);
            return 1;
        }
        printf("PASS %-24s N= 5 tied_cores=%d S=[%a,%a]\n", "P5_triple_tie", tie_cnt, S0.lo, S0.hi);
    }

    if (run_selftest() != 0) return 1;
    printf("ALL C99 CERTIFICATIONS PASS\n");
    return 0;
}
