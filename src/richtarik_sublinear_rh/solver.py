"""Exact O(N log N) C99 solvers for Richtarik's RH system and general rank-r
spike-deflated Chebyshev nu=1/2 / uniform Kaczmarz least-squares solvers."""

from __future__ import annotations

import ctypes
import platform
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Callable

import numpy as np

_C_SRC = Path(__file__).resolve().parent / "fast_core.c"
_LIB_CACHE: ctypes.CDLL | None = None


def load_fast_core() -> ctypes.CDLL:
    global _LIB_CACHE
    if _LIB_CACHE is not None:
        return _LIB_CACHE
    ext = ".dylib" if platform.system() == "Darwin" else ".so"
    lib_path = Path(tempfile.gettempdir()) / f"librichtarik_sublinear_rh_v1{ext}"
    if (not lib_path.exists()) or (_C_SRC.stat().st_mtime > lib_path.stat().st_mtime):
        compiler = "clang" if platform.system() == "Darwin" else "cc"
        cmd = [compiler, "-O3", "-shared", "-fPIC", str(_C_SRC), "-o", str(lib_path), "-lm"]
        subprocess.run(cmd, check=True)
    lib = ctypes.CDLL(str(lib_path))
    dptr = ctypes.POINTER(ctypes.c_double)
    for fn_name in ("matvec_UT", "matvec_U"):
        fn = getattr(lib, fn_name)
        fn.argtypes = [ctypes.c_int, dptr, dptr, dptr]
        fn.restype = None
    for fn_name in (
        "run_gd",
        "run_cheb",
        "run_nag",
        "run_gd_defl",
        "run_cheb_defl",
        "run_golden_mix_defl",
        "run_cgnr",
    ):
        fn = getattr(lib, fn_name)
        fn.argtypes = [ctypes.c_int, ctypes.c_longlong, dptr, dptr, dptr]
        fn.restype = None
    lib.exact_mobius_solution.argtypes = [ctypes.c_int, dptr, dptr, dptr]
    lib.exact_mobius_solution.restype = None
    _LIB_CACHE = lib
    return lib


def run_richtarik_solver(method: str, N: int, K: int, return_y: bool = False):
    """Run one of {'gd', 'cheb', 'nag', 'gd_defl', 'cheb_defl', 'golden_mix_defl', 'cgnr'}."""
    lib = load_fast_core()
    fn = getattr(lib, f"run_{method}")
    rel_res = ctypes.c_double(0.0)
    ynorm = ctypes.c_double(0.0)
    y_arr = np.empty(N, dtype=np.float64) if return_y else None
    y_ptr = y_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if return_y else None
    t0 = time.perf_counter()
    fn(int(N), int(K), y_ptr, ctypes.byref(rel_res), ctypes.byref(ynorm))
    dt = time.perf_counter() - t0
    if return_y:
        return rel_res.value, ynorm.value, dt, y_arr
    return rel_res.value, ynorm.value, dt


def exact_mobius_inverse(N: int):
    """Return (y_star, ynorm, rel_res) solving U^T y* = w in O(N log N)."""
    lib = load_fast_core()
    y_star = np.empty(N, dtype=np.float64)
    yn = ctypes.c_double(0.0)
    rr = ctypes.c_double(0.0)
    lib.exact_mobius_solution(
        int(N),
        y_star.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(yn),
        ctypes.byref(rr),
    )
    return y_star, yn.value, rr.value


def spike_deflated_chebyshev(
    A: np.ndarray,
    b: np.ndarray,
    steps: int,
    rank: int = 1,
    power_iters: int = 6,
    seed: int = 0,
) -> tuple[np.ndarray, float]:
    """General-purpose Rank-r Spike-Deflated Chebyshev nu=1/2 solver for
    min_x 0.5 ||A x - b||_2^2 when A has `rank` large outlier singular values
    (e.g., attention-sink features, DC modes, or rank-1 dominated operators).

    Returns (x_k, relative_residual).
    """
    m, n = A.shape
    rng = np.random.default_rng(seed)
    # Lightweight randomized range-finder for top `rank` right singular vectors
    V = np.zeros((n, rank), dtype=np.float64)
    U = np.zeros((m, rank), dtype=np.float64)
    S = np.zeros(rank, dtype=np.float64)

    A_rem = A.astype(np.float64, copy=True)
    for r in range(rank):
        v = rng.standard_normal(n)
        v /= np.linalg.norm(v)
        for _ in range(power_iters):
            u = A_rem @ v
            un = float(np.linalg.norm(u))
            if un <= 1e-15:
                break
            v = A_rem.T @ u
            vn = float(np.linalg.norm(v))
            if vn <= 1e-15:
                break
            v /= vn
        u = A_rem @ v
        s = float(np.linalg.norm(u))
        if s <= 1e-15:
            V = V[:, :r]
            U = U[:, :r]
            S = S[:r]
            break
        u /= s
        V[:, r] = v
        U[:, r] = u
        S[r] = s
        A_rem -= s * np.outer(u, v)

    # Estimate bulk spectral norm s_{rank+1}^2 via 6 power steps on A_rem
    v = rng.standard_normal(n)
    v /= np.linalg.norm(v)
    s_bulk = 0.0
    for _ in range(max(power_iters, 8)):
        u = A_rem @ v
        s_bulk = float(np.linalg.norm(u))
        if s_bulk <= 1e-15:
            break
        v = A_rem.T @ u
        v /= np.linalg.norm(v)

    b_q = b - U @ (U.T @ b) if U.shape[1] > 0 else b.copy()
    if s_bulk <= 1e-15 or steps <= 0:
        x_perp = np.zeros(n, dtype=np.float64)
    else:
        # Safety margin 1.1x ensures h * ||A_rem||_op^2 <= 1/2
        h = 1.0 / (2.2 * s_bulk * s_bulk)
        x_prev = np.zeros(n, dtype=np.float64)
        x_curr = 2.0 * h * (A_rem.T @ b_q)
        for j in range(1, steps):
            grad = A_rem.T @ (A_rem @ x_curr - b_q)
            x_next = x_curr + (j / (j + 2.0)) * (x_curr - x_prev) - (4.0 * (j + 1.0) / (j + 2.0)) * h * grad
            x_prev, x_curr = x_curr, x_next
        x_perp = x_curr

    # Exact optimal coefficients along the deflated spikes
    if U.shape[1] > 0:
        r_rem = b - A @ x_perp
        alpha = (U.T @ r_rem) / S
        x_tot = x_perp + V @ alpha
    else:
        x_tot = x_perp

    rel_res = float(np.linalg.norm(A @ x_tot - b) / np.linalg.norm(b))
    return x_tot, rel_res


def deflated_uniform_kaczmarz(
    A_perp: np.ndarray,
    b_q: np.ndarray,
    steps: int,
    step_scale: float | None = None,
    seed: int = 0,
) -> np.ndarray:
    """Uniform randomized Kaczmarz on a rank-1-deflated operator A_perp."""
    m, n = A_perp.shape
    row_sq = np.sum(A_perp * A_perp, axis=1)
    eta = (1.0 / (2.0 * float(row_sq.max()))) if step_scale is None else float(step_scale)
    rng = np.random.default_rng(seed)
    x = np.zeros(n, dtype=np.float64)
    for i in rng.integers(0, m, size=steps):
        ai = A_perp[i]
        x -= eta * float(np.dot(ai, x) - b_q[i]) * ai
    return x
