# Sublinear $\sqrt{N}$ and Linear $N$ Acceleration for Richtárik's Convex-Optimization RH Criterion

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25671501.svg)](https://doi.org/10.5281/zenodo.25671501)


Companion paper, exact $O(N \log N)$ C99/Python solvers, general-purpose Rank-$r$ Spike-Deflated Chebyshev $\nu=\frac{1}{2}$ + Uniform Kaczmarz library, and zero-Mathlib Lean 4.37.1 formal certificate (`51` theorems, `leanchecker --fresh` clean).

## Main Results

Building on Peter Richtárik's monograph *Convex Optimization and the Riemann Hypothesis* (`v0.36a`, Dec 2026), we show that two structural bottlenecks inflate his $k_N = N^2$ gradient-descent test ($O(N^4)$ flops, $O(N^2)$ memory) on $U_{m,n} = \lfloor m/n \rfloor$, $w_n = N + 1 - n$:

1. **Exact Rank-1 Spectral Gap ($s_2(U)^2 < N^2$):** Writing $U = a b^\top - E$ ($a_m = m$, $b_n = 1/n$) leaves every entry $E_{m,n} = (m \bmod n)/n \in [0, 1)$, so $\|E\|_F^2 < N^2$ for all $N \ge 1$. Projecting onto $a^\perp = \{y : \sum m y_m = 0\}$ (no SVD) multiplies the admissible step size by $N$ (to $h_N^\perp = 1/(2N^2)$) and flattens stochastic Kaczmarz row-norm skew from $3.58 \times 10^8\times$ ($N=1024$) to a universal constant $\le 8/3 \approx 2.67\times$.
2. **Chebyshev $\nu = \frac{1}{2}$ Semi-Iteration + Exact $O(N\log N)$ Matvecs:** Replacing Landweber GD by the 3-term second-kind Chebyshev filter $p_k(u) = U_k(1-2u)/(k+1)$ halves every remaining iteration exponent, while summation by parts executes both $U^\top y$ and $U r$ in $O(N\log N)$ flops and $O(N)$ memory.

| Method | Step / Cost | RH Min $k_N$ | RH Test $k_N$ | Uncond. ($\Theta\le 1$) | Total Ops |
|---|---|---|---|---|---|
| Richtárik GD (`v0.36a`) | $1/(2N^3)$ / $O(N^2)$ | $k_N/N \to \infty$ | $N^2$ | $N^3$ | $O(N^4)$ |
| Cheb-$\frac{1}{2}$ (undeflated) | $1/(2N^3)$ / $O(N\log N)$ | $k_N/\sqrt{N} \to \infty$ | $N$ | $N^{3/2}$ | $O(N^2\log N)$ |
| Rank-1 Deflated GD / Uniform RK | $1/(2N^2)$ / $O(N\log N)$ | $k_N \to \infty$ | $N$ | $N^2$ | $O(N^2\log N)$ |
| **Rank-1 Deflated Cheb-$\frac{1}{2}$** | **$1/(2N^2)$ / $O(N\log N)$** | **$k_N \to \infty$** | **$\lceil\sqrt{N}\rceil$** | **$N$** | **$O(N^{3/2}\log N)$** |

At **$N = 65{,}536$** ($k = 256$ steps), Deflated Chebyshev $\nu=\frac{1}{2}$ reaches relative residual `0.015398` in **`0.51 s`** on a single Apple M1 Max core.

We also document two traps for practitioners: (i) unregularized CGNR hits exact zero residual at $k = N$ by Cayley--Hamilton regardless of RH, and (ii) row-Jacobi scaling $\mathrm{diag}(n) U^\top$ reduces $\kappa(U^\top)$ by $156\times$ precisely because it shifts the Mellin--Plancherel critical line from $\sigma = \frac{1}{2}$ to $\sigma = \frac{3}{2}$ (where $\zeta$ has no zeros), letting the weighted residual vanish while the true unweighted residual blows up (`1.668` at $N=256, k=32$).

## Quick Start

```bash
pip install -e .
pytest -q -W error
```

```python
from richtarik_sublinear_rh import run_richtarik_solver, spike_deflated_chebyshev

# Run sublinear k = sqrt(N) = 256 RH test at N = 65,536 (~0.5 s in C99):
rel_res, y_norm, sec = run_richtarik_solver("cheb_defl", N=65536, K=256)
print(f"N=65536, k=256: rel_res={rel_res:.6f}, time={sec:.3f}s")
```

## Lean 4.37.1 Verification (Zero Mathlib)

```bash
lean -o RichtarikAcceleratedRH2026.olean lean/RichtarikAcceleratedRH2026.lean
LEAN_PATH=".:$(lean --print-libdir)" leanchecker --fresh RichtarikAcceleratedRH2026
```

## Contents
- `paper/main.pdf` & `paper/main.tex`: 12-page standalone paper (`0` warnings, `0` overfull boxes).
- `lean/RichtarikAcceleratedRH2026.lean`: 51 zero-Mathlib Lean 4.37.1 theorems (`import Init` only, `0` `sorry`, `0` custom axioms).
- `src/richtarik_sublinear_rh/`: Exact $O(N\log N)$ C99 engine + reusable `spike_deflated_chebyshev` and `deflated_uniform_kaczmarz` solvers.

Contact: jouni@helminen.co
