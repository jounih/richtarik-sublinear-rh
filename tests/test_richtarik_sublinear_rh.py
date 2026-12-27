"""Standalone test suite for richtarik-sublinear-rh."""

from __future__ import annotations

import math
import numpy as np

from richtarik_sublinear_rh import (
    deflated_uniform_kaczmarz,
    exact_mobius_inverse,
    run_richtarik_solver,
    spike_deflated_chebyshev,
)


def test_richtarik_figure_2_2_and_sublinear_compression():
    N = 64
    rr_gd_n, _, _ = run_richtarik_solver("gd", N, N)
    rr_gd_n2, _, _ = run_richtarik_solver("gd", N, N * N)
    rr_gdd_n, _, _ = run_richtarik_solver("gd_defl", N, N)
    rr_chd_sn, yn_chd, _ = run_richtarik_solver("cheb_defl", N, 8)
    assert abs(rr_gd_n - 0.791714) < 1e-5
    assert abs(rr_gd_n2 - 0.390991) < 1e-5
    assert abs(rr_gdd_n - rr_gd_n2) < 0.005
    assert rr_chd_sn < rr_gd_n2
    ceil_c = 1.0 + (0.5 + math.sqrt(3.0) / (2.0 * math.sqrt(N))) * (8 + 1) * math.sqrt(N)
    assert yn_chd <= ceil_c


def test_exact_mobius_inverse():
    for N in (16, 64, 256):
        y_star, yn, rr = exact_mobius_inverse(N)
        assert rr < 1e-12
        assert yn > 0.0


def test_golden_pair_endpoint_zero_and_low_freq_floor():
    def at_zero(n: int) -> int:
        a, b = 1, 0
        for _ in range(n):
            a, b = b, -a
        return a

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    for k in (6, 10):
        assert at_zero(k // 2) == 0 and at_zero(int(k / (2.0 * phi))) == 0


def test_uniform_kaczmarz_flattening():
    N = 128
    m = np.arange(1, N + 1, dtype=np.float64)[:, None]
    n = np.arange(1, N + 1, dtype=np.float64)[None, :]
    U = m // n
    E = (m / n) - U
    row_e = np.sum(E.T ** 2, axis=1)
    assert row_e[0] == 0.0
    assert float(row_e[1:].max() / row_e[1:].min()) < 2.75

    UT = U.T
    w = np.arange(N, 0, -1, dtype=np.float64)
    a = np.arange(1, N + 1, dtype=np.float64)
    a_hat = a / np.linalg.norm(a)
    u1 = UT @ a_hat
    u1_hat = u1 / np.linalg.norm(u1)
    A_perp = (np.eye(N) - np.outer(u1_hat, u1_hat)) @ UT @ (np.eye(N) - np.outer(a_hat, a_hat))
    wq = w - float(np.dot(u1_hat, w)) * u1_hat
    y = deflated_uniform_kaczmarz(A_perp, wq, steps=N, step_scale=1.0 / (2.0 * N), seed=2026)
    assert float(np.linalg.norm(A_perp @ y - wq) / np.linalg.norm(w)) < 0.35


def test_general_spike_deflated_chebyshev_beats_gd():
    rng = np.random.default_rng(123)
    m, n = 256, 64
    U_x, _ = np.linalg.qr(rng.standard_normal((m, n)))
    V_x, _ = np.linalg.qr(rng.standard_normal((n, n)))
    s = np.geomspace(1.0, 0.1, n)
    s[0] = 50.0  # giant rank-1 outlier spike
    A = (U_x * s) @ V_x.T
    x_true = rng.standard_normal(n)
    b = A @ x_true
    x_hat, res_defl = spike_deflated_chebyshev(A, b, steps=12, rank=1, power_iters=6, seed=0)
    # Compare against 12 steps of un-deflated GD
    h = 1.0 / (2.0 * s[0] ** 2)
    x_gd = np.zeros(n)
    for _ in range(12):
        x_gd -= h * (A.T @ (A @ x_gd - b))
    err_defl = float(np.linalg.norm(x_hat - x_true) / np.linalg.norm(x_true))
    err_gd = float(np.linalg.norm(x_gd - x_true) / np.linalg.norm(x_true))
    assert res_defl < 0.03
    assert err_defl < 0.25 * err_gd
