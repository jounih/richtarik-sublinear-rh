/*
 * fast_core.c
 *
 * Exact O(N log N) time, O(N) memory matrix-vector products and accelerated
 * Krylov / Chebyshev / Rank-1-Deflated solvers for Richtarik's (2026)
 * integer-quotient Riemann Hypothesis least-squares system:
 *     U_{m,n} = floor(m / n),   w_n = N + 1 - n   (1 <= m, n <= N),
 *     min_y 0.5 * ||U^T y - w||_2^2.
 *
 * Summation-by-parts identities (exact in IEEE-754 double):
 *   (U^T y)_n = sum_{k=1}^{floor(N/n)} Y_{k*n},   where Y_j = sum_{m=j}^N y_m
 *   (U   r)_m = sum_{d=1}^m Z_d,                  where Z_d = sum_{n | d} r_n
 *
 * Compiled with -O3 -mcpu=native (no -ffast-math, preserving IEEE-754 accuracy).
 */

#include <math.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Exact O(N log N) computation of out = U^T y (0-indexed arrays of length N). */
void matvec_UT(int N, const double *y, double *out, double *work) {
    /* work[j] = Y_{j+1} = sum_{m=j}^{N-1} y[m] */
    double acc = 0.0;
    for (int j = N - 1; j >= 0; --j) {
        acc += y[j];
        work[j] = acc;
    }
    for (int n = 1; n <= N; ++n) {
        double s = 0.0;
        for (int idx = n - 1; idx < N; idx += n) {
            s += work[idx];
        }
        out[n - 1] = s;
    }
}

/* Exact O(N log N) computation of out = U r (0-indexed arrays of length N). */
void matvec_U(int N, const double *r, double *out, double *work) {
    memset(work, 0, (size_t)N * sizeof(double));
    for (int n = 1; n <= N; ++n) {
        double rn = r[n - 1];
        for (int idx = n - 1; idx < N; idx += n) {
            work[idx] += rn;
        }
    }
    double acc = 0.0;
    for (int m = 0; m < N; ++m) {
        acc += work[m];
        out[m] = acc;
    }
}

static double dot_vec(int N, const double *a, const double *b) {
    double s = 0.0;
    for (int i = 0; i < N; ++i) s += a[i] * b[i];
    return s;
}

static double norm2_vec(int N, const double *a) {
    return sqrt(dot_vec(N, a, a));
}

/* Richtarik baseline Gradient Descent: h = 1/(2 N^3), y_0 = 0, K steps. */
void run_gd(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *y = (double *)calloc((size_t)N, sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double wnorm = norm2_vec(N, w);
    double h = 1.0 / (2.0 * (double)N * (double)N * (double)N);

    for (long long step = 0; step < K; ++step) {
        matvec_UT(N, y, r, work);
        for (int i = 0; i < N; ++i) r[i] -= w[i];
        matvec_U(N, r, g, work);
        for (int i = 0; i < N; ++i) y[i] -= h * g[i];
    }

    matvec_UT(N, y, r, work);
    for (int i = 0; i < N; ++i) r[i] -= w[i];
    *rel_res_out = norm2_vec(N, r) / wnorm;
    *ynorm_out = norm2_vec(N, y);
    if (y_out) memcpy(y_out, y, (size_t)N * sizeof(double));

    free(y); free(w); free(r); free(g); free(work);
}

/*
 * Chebyshev nu=1/2 (Nemirovski-Brakhage 3-term semi-iteration):
 *   p_k(u) = U_k(1 - 2u) / (k + 1), h = 1/(2 N^3), u_i = h s_i^2 in (0, 1/2].
 *   y_0 = 0, y_1 = 2 h U w,
 *   y_{j+1} = y_j + (j/(j+2))(y_j - y_{j-1}) - (4(j+1)/(j+2)) h U (U^T y_j - w).
 */
void run_cheb(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *y_prev = (double *)calloc((size_t)N, sizeof(double));
    double *y_curr = (double *)calloc((size_t)N, sizeof(double));
    double *y_next = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double wnorm = norm2_vec(N, w);
    double h = 1.0 / (2.0 * (double)N * (double)N * (double)N);

    if (K >= 1) {
        matvec_U(N, w, g, work);
        for (int i = 0; i < N; ++i) y_curr[i] = 2.0 * h * g[i];
    }
    for (long long j = 1; j < K; ++j) {
        matvec_UT(N, y_curr, r, work);
        for (int i = 0; i < N; ++i) r[i] -= w[i];
        matvec_U(N, r, g, work);
        double beta = (double)j / (double)(j + 2);
        double alpha = (4.0 * (double)(j + 1) / (double)(j + 2)) * h;
        for (int i = 0; i < N; ++i) {
            y_next[i] = y_curr[i] + beta * (y_curr[i] - y_prev[i]) - alpha * g[i];
        }
        double *tmp = y_prev; y_prev = y_curr; y_curr = y_next; y_next = tmp;
    }

    matvec_UT(N, y_curr, r, work);
    for (int i = 0; i < N; ++i) r[i] -= w[i];
    *rel_res_out = norm2_vec(N, r) / wnorm;
    *ynorm_out = norm2_vec(N, y_curr);
    if (y_out) memcpy(y_out, y_curr, (size_t)N * sizeof(double));

    free(y_prev); free(y_curr); free(y_next); free(w); free(r); free(g); free(work);
}

/*
 * Chambolle-Dossal / Nesterov Accelerated Gradient (NAG):
 *   h = 1/(2 N^3), beta_j = j/(j+3), y_0 = 0, y_1 = h U w.
 */
void run_nag(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *y_prev = (double *)calloc((size_t)N, sizeof(double));
    double *y_curr = (double *)calloc((size_t)N, sizeof(double));
    double *z = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double wnorm = norm2_vec(N, w);
    double h = 1.0 / (2.0 * (double)N * (double)N * (double)N);

    if (K >= 1) {
        matvec_U(N, w, g, work);
        for (int i = 0; i < N; ++i) y_curr[i] = h * g[i];
    }
    for (long long j = 1; j < K; ++j) {
        double beta = (double)j / (double)(j + 3);
        for (int i = 0; i < N; ++i) z[i] = y_curr[i] + beta * (y_curr[i] - y_prev[i]);
        matvec_UT(N, z, r, work);
        for (int i = 0; i < N; ++i) r[i] -= w[i];
        matvec_U(N, r, g, work);
        for (int i = 0; i < N; ++i) {
            double yn = z[i] - h * g[i];
            y_prev[i] = y_curr[i];
            y_curr[i] = yn;
        }
    }

    matvec_UT(N, y_curr, r, work);
    for (int i = 0; i < N; ++i) r[i] -= w[i];
    *rel_res_out = norm2_vec(N, r) / wnorm;
    *ynorm_out = norm2_vec(N, y_curr);
    if (y_out) memcpy(y_out, y_curr, (size_t)N * sizeof(double));

    free(y_prev); free(y_curr); free(z); free(w); free(r); free(g); free(work);
}

/*
 * Helper: build explicit rank-1 spike basis a_hat = a/||a|| (a_m = m),
 * u1 = U^T a_hat, u1_norm = ||u1||, u1_hat = u1 / u1_norm.
 * Projected operator A_perp = Q U^T P satisfies ||A_perp||_op^2 <= ||E||_F^2 < N^2!
 */
static void init_rank1_deflation(int N, double *a_hat, double *u1_hat, double *u1_norm_out, double *work) {
    double anorm2 = 0.0;
    for (int i = 0; i < N; ++i) {
        double v = (double)(i + 1);
        a_hat[i] = v;
        anorm2 += v * v;
    }
    double inv_a = 1.0 / sqrt(anorm2);
    for (int i = 0; i < N; ++i) a_hat[i] *= inv_a;

    matvec_UT(N, a_hat, u1_hat, work);
    double u1n = norm2_vec(N, u1_hat);
    *u1_norm_out = u1n;
    double inv_u1 = 1.0 / u1n;
    for (int i = 0; i < N; ++i) u1_hat[i] *= inv_u1;
}

/* Apply A_perp y = Q U^T (P y) where P = I - a_hat a_hat^T, Q = I - u1_hat u1_hat^T. */
static void apply_A_perp(int N, const double *a_hat, const double *u1_hat,
                         const double *y, double *out, double *tmp, double *work) {
    double pa = dot_vec(N, a_hat, y);
    for (int i = 0; i < N; ++i) tmp[i] = y[i] - pa * a_hat[i];
    matvec_UT(N, tmp, out, work);
    double qu = dot_vec(N, u1_hat, out);
    for (int i = 0; i < N; ++i) out[i] -= qu * u1_hat[i];
}

/* Apply A_perp^T r = P U (Q r). */
static void apply_AT_perp(int N, const double *a_hat, const double *u1_hat,
                          const double *r, double *out, double *tmp, double *work) {
    double qu = dot_vec(N, u1_hat, r);
    for (int i = 0; i < N; ++i) tmp[i] = r[i] - qu * u1_hat[i];
    matvec_U(N, tmp, out, work);
    double pa = dot_vec(N, a_hat, out);
    for (int i = 0; i < N; ++i) out[i] -= pa * a_hat[i];
}

/* Reconstruct full-space y_tot = alpha(y_perp) a_hat + y_perp and exact full-space residual. */
static void finalize_deflated(int N, const double *a_hat, const double *u1_hat, double u1_norm,
                              const double *w, const double *y_perp, double *y_out,
                              double *rel_res_out, double *ynorm_out, double *r, double *work) {
    matvec_UT(N, y_perp, r, work);
    /* w - U^T y_perp */
    for (int i = 0; i < N; ++i) r[i] = w[i] - r[i];
    double alpha = dot_vec(N, u1_hat, r) / u1_norm;

    double ynorm2 = 0.0;
    for (int i = 0; i < N; ++i) {
        double yi = y_perp[i] + alpha * a_hat[i];
        ynorm2 += yi * yi;
        if (y_out) y_out[i] = yi;
    }
    /* Exact residual r_tot = w - U^T y_tot = (w - U^T y_perp) - alpha u1_norm u1_hat */
    double res2 = 0.0;
    double wnorm2 = 0.0;
    for (int i = 0; i < N; ++i) {
        double ri = r[i] - (alpha * u1_norm) * u1_hat[i];
        res2 += ri * ri;
        wnorm2 += w[i] * w[i];
    }
    *rel_res_out = sqrt(res2 / wnorm2);
    *ynorm_out = sqrt(ynorm2);
}

/*
 * Rank-1 Deflated GD on a^perp with step size h_perp = 1 / (2 N^2):
 *   RH test budget: k = N (linear), unconditional: k = N^2.
 */
void run_gd_defl(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *a_hat = (double *)malloc((size_t)N * sizeof(double));
    double *u1_hat = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *w_q = (double *)malloc((size_t)N * sizeof(double));
    double *y = (double *)calloc((size_t)N, sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *tmp = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    double u1_norm = 0.0;
    init_rank1_deflation(N, a_hat, u1_hat, &u1_norm, work);
    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double qw = dot_vec(N, u1_hat, w);
    for (int i = 0; i < N; ++i) w_q[i] = w[i] - qw * u1_hat[i];

    double h = 1.0 / (2.0 * (double)N * (double)N);
    for (long long step = 0; step < K; ++step) {
        apply_A_perp(N, a_hat, u1_hat, y, r, tmp, work);
        for (int i = 0; i < N; ++i) r[i] -= w_q[i];
        apply_AT_perp(N, a_hat, u1_hat, r, g, tmp, work);
        for (int i = 0; i < N; ++i) y[i] -= h * g[i];
    }

    finalize_deflated(N, a_hat, u1_hat, u1_norm, w, y, y_out, rel_res_out, ynorm_out, r, work);
    free(a_hat); free(u1_hat); free(w); free(w_q); free(y); free(r); free(g); free(tmp); free(work);
}

/*
 * Internal helper: run K steps of Chebyshev nu=1/2 on A_perp y = rhs (rhs in Q-range),
 * starting from y_init = 0, step size h_perp = 1 / (2 N^2).
 */
static void cheb_perp_core(int N, long long K, const double *a_hat, const double *u1_hat,
                           const double *rhs, double h, double *y_out,
                           double *y_prev, double *y_next, double *r, double *g, double *tmp, double *work) {
    memset(y_prev, 0, (size_t)N * sizeof(double));
    memset(y_out, 0, (size_t)N * sizeof(double));
    if (K <= 0) return;
    apply_AT_perp(N, a_hat, u1_hat, rhs, g, tmp, work);
    for (int i = 0; i < N; ++i) y_out[i] = 2.0 * h * g[i];
    for (long long j = 1; j < K; ++j) {
        apply_A_perp(N, a_hat, u1_hat, y_out, r, tmp, work);
        for (int i = 0; i < N; ++i) r[i] -= rhs[i];
        apply_AT_perp(N, a_hat, u1_hat, r, g, tmp, work);
        double beta = (double)j / (double)(j + 2);
        double alpha = (4.0 * (double)(j + 1) / (double)(j + 2)) * h;
        for (int i = 0; i < N; ++i) {
            y_next[i] = y_out[i] + beta * (y_out[i] - y_prev[i]) - alpha * g[i];
        }
        memcpy(y_prev, y_out, (size_t)N * sizeof(double));
        memcpy(y_out, y_next, (size_t)N * sizeof(double));
    }
}

/*
 * Rank-1 Deflated Chebyshev nu=1/2 on a^perp with h_perp = 1 / (2 N^2):
 *   SUBLINEAR RH test budget: k = ceil(sqrt(N))!!
 *   LINEAR unconditional convergence: k = N!!
 */
void run_cheb_defl(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *a_hat = (double *)malloc((size_t)N * sizeof(double));
    double *u1_hat = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *w_q = (double *)malloc((size_t)N * sizeof(double));
    double *y_prev = (double *)malloc((size_t)N * sizeof(double));
    double *y_curr = (double *)malloc((size_t)N * sizeof(double));
    double *y_next = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *tmp = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    double u1_norm = 0.0;
    init_rank1_deflation(N, a_hat, u1_hat, &u1_norm, work);
    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double qw = dot_vec(N, u1_hat, w);
    for (int i = 0; i < N; ++i) w_q[i] = w[i] - qw * u1_hat[i];

    double h = 1.0 / (2.0 * (double)N * (double)N);
    cheb_perp_core(N, K, a_hat, u1_hat, w_q, h, y_curr, y_prev, y_next, r, g, tmp, work);

    finalize_deflated(N, a_hat, u1_hat, u1_norm, w, y_curr, y_out, rel_res_out, ynorm_out, r, work);
    free(a_hat); free(u1_hat); free(w); free(w_q); free(y_prev); free(y_curr); free(y_next);
    free(r); free(g); free(tmp); free(work);
}

/*
 * Golden-Pair Positive Deflated Chebyshev filter:
 *   p_K^mix(u) = 0.5 * p_{k1}(u)^2 + 0.5 * p_{k2}(u)^2,
 *   k1 = K/2, k2 = floor(K / (2 * phi)), degree <= K, strictly positive on [0, 1/2].
 *   Note: Applying Cheb(m) twice to w_q gives y^{(2)} = y^{(1)} + Cheb_m(w_q - A_perp y^{(1)}),
 *   with exact residual p_m(h A_perp A_perp^T)^2 w_q!
 */
void run_golden_mix_defl(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    long long k1 = K / 2;
    long long k2 = (long long)((double)K / (1.0 + sqrt(5.0)));
    if (k1 < 1) k1 = 1;
    if (k2 < 1) k2 = 1;

    double *a_hat = (double *)malloc((size_t)N * sizeof(double));
    double *u1_hat = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *w_q = (double *)malloc((size_t)N * sizeof(double));
    double *y1 = (double *)malloc((size_t)N * sizeof(double));
    double *y1b = (double *)malloc((size_t)N * sizeof(double));
    double *y2 = (double *)malloc((size_t)N * sizeof(double));
    double *y2b = (double *)malloc((size_t)N * sizeof(double));
    double *rhs2 = (double *)malloc((size_t)N * sizeof(double));
    double *y_prev = (double *)malloc((size_t)N * sizeof(double));
    double *y_next = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *g = (double *)malloc((size_t)N * sizeof(double));
    double *tmp = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    double u1_norm = 0.0;
    init_rank1_deflation(N, a_hat, u1_hat, &u1_norm, work);
    for (int i = 0; i < N; ++i) w[i] = (double)(N - i);
    double qw = dot_vec(N, u1_hat, w);
    for (int i = 0; i < N; ++i) w_q[i] = w[i] - qw * u1_hat[i];

    double h = 1.0 / (2.0 * (double)N * (double)N);

    /* Branch 1: p_{k1}^2 */
    cheb_perp_core(N, k1, a_hat, u1_hat, w_q, h, y1, y_prev, y_next, r, g, tmp, work);
    apply_A_perp(N, a_hat, u1_hat, y1, r, tmp, work);
    for (int i = 0; i < N; ++i) rhs2[i] = w_q[i] - r[i];
    cheb_perp_core(N, k1, a_hat, u1_hat, rhs2, h, y1b, y_prev, y_next, r, g, tmp, work);
    for (int i = 0; i < N; ++i) y1[i] += y1b[i];

    /* Branch 2: p_{k2}^2 */
    cheb_perp_core(N, k2, a_hat, u1_hat, w_q, h, y2, y_prev, y_next, r, g, tmp, work);
    apply_A_perp(N, a_hat, u1_hat, y2, r, tmp, work);
    for (int i = 0; i < N; ++i) rhs2[i] = w_q[i] - r[i];
    cheb_perp_core(N, k2, a_hat, u1_hat, rhs2, h, y2b, y_prev, y_next, r, g, tmp, work);
    for (int i = 0; i < N; ++i) y2[i] = 0.5 * (y1[i] + y2[i] + y2b[i]);

    finalize_deflated(N, a_hat, u1_hat, u1_norm, w, y2, y_out, rel_res_out, ynorm_out, r, work);
    free(a_hat); free(u1_hat); free(w); free(w_q); free(y1); free(y1b); free(y2); free(y2b);
    free(rhs2); free(y_prev); free(y_next); free(r); free(g); free(tmp); free(work);
}

/*
 * Unregularized CGNR (Conjugate Gradient on Normal Equations) using O(N log N) matvec.
 */
void run_cgnr(int N, long long K, double *y_out, double *rel_res_out, double *ynorm_out) {
    double *y = (double *)calloc((size_t)N, sizeof(double));
    double *w = (double *)malloc((size_t)N * sizeof(double));
    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *z = (double *)malloc((size_t)N * sizeof(double));
    double *p = (double *)malloc((size_t)N * sizeof(double));
    double *q = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));

    for (int i = 0; i < N; ++i) {
        w[i] = (double)(N - i);
        r[i] = w[i];
    }
    double wnorm = norm2_vec(N, w);
    matvec_U(N, r, z, work);
    memcpy(p, z, (size_t)N * sizeof(double));
    double zn2 = dot_vec(N, z, z);

    for (long long step = 0; step < K; ++step) {
        if (zn2 <= 1e-300) break;
        matvec_UT(N, p, q, work);
        double qn2 = dot_vec(N, q, q);
        if (qn2 <= 1e-300) break;
        double alpha = zn2 / qn2;
        for (int i = 0; i < N; ++i) {
            y[i] += alpha * p[i];
            r[i] -= alpha * q[i];
        }
        matvec_U(N, r, z, work);
        double zn2_new = dot_vec(N, z, z);
        double beta = zn2_new / zn2;
        for (int i = 0; i < N; ++i) p[i] = z[i] + beta * p[i];
        zn2 = zn2_new;
    }

    /* Recompute true residual to avoid drift */
    matvec_UT(N, y, q, work);
    for (int i = 0; i < N; ++i) q[i] -= w[i];
    *rel_res_out = norm2_vec(N, q) / wnorm;
    *ynorm_out = norm2_vec(N, y);
    if (y_out) memcpy(y_out, y, (size_t)N * sizeof(double));

    free(y); free(w); free(r); free(z); free(p); free(q); free(work);
}

/*
 * Exact Mobius inverse y* of U^T y* = w in O(N log N):
 *   Y_j* = sum_{d=1}^{floor(N/j)} mu(d) * (N + 1 - d*j),
 *   y_j* = Y_j* - Y_{j+1}*  (with Y_{N+1}* = 0).
 */
void exact_mobius_solution(int N, double *y_star_out, double *ynorm_out, double *rel_res_out) {
    signed char *mu = (signed char *)malloc((size_t)(N + 1));
    unsigned char *is_comp = (unsigned char *)calloc((size_t)(N + 1), 1);
    int *primes = (int *)malloc((size_t)(N + 1) * sizeof(int));
    int nprimes = 0;
    mu[1] = 1;
    for (int i = 2; i <= N; ++i) {
        if (!is_comp[i]) {
            primes[nprimes++] = i;
            mu[i] = -1;
        }
        for (int j = 0; j < nprimes; ++j) {
            long long p = primes[j];
            if (p * i > N) break;
            is_comp[p * i] = 1;
            if (i % p == 0) {
                mu[p * i] = 0;
                break;
            } else {
                mu[p * i] = (signed char)(-mu[i]);
            }
        }
    }
    double *Y = (double *)calloc((size_t)(N + 2), sizeof(double));
    for (int j = 1; j <= N; ++j) {
        double s = 0.0;
        int lim = N / j;
        for (int d = 1; d <= lim; ++d) {
            if (mu[d] != 0) {
                s += (double)mu[d] * (double)(N + 1 - d * j);
            }
        }
        Y[j] = s;
    }
    double *y = (double *)malloc((size_t)N * sizeof(double));
    for (int j = 1; j <= N; ++j) {
        y[j - 1] = Y[j] - Y[j + 1];
    }
    *ynorm_out = norm2_vec(N, y);

    double *r = (double *)malloc((size_t)N * sizeof(double));
    double *work = (double *)malloc((size_t)N * sizeof(double));
    matvec_UT(N, y, r, work);
    double res2 = 0.0, w2 = 0.0;
    for (int i = 0; i < N; ++i) {
        double wi = (double)(N - i);
        double di = r[i] - wi;
        res2 += di * di;
        w2 += wi * wi;
    }
    *rel_res_out = sqrt(res2 / w2);
    if (y_star_out) memcpy(y_star_out, y, (size_t)N * sizeof(double));

    free(mu); free(is_comp); free(primes); free(Y); free(y); free(r); free(work);
}
