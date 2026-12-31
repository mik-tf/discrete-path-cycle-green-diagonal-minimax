# Exact Closed-Form Active-Core Minimax and Vertex-Spike Supremum for the Discrete Green's Diagonal on Finite Paths and Cycles

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837450.svg)](https://doi.org/10.5281/zenodo.25837450)

Archived at [doi:10.5281/zenodo.25837450](https://doi.org/10.5281/zenodo.25837450).

For the $N$-vertex path Laplacian $L$ ($N \ge 2$) with Robin boundary weights $\alpha, \beta > 0$ and a nonnegative vertex budget $\sum_{j=1}^N w_j = M > 0$, this research paper determines the exact global supremum and unique global infimum of the worst-case pointwise Green's diagonal $S_N(w; \alpha, \beta) = \max_j (L + \mathrm{diag}(w))^{-1}_{jj}$, together with the analogous exact formulas on the cycle $C_N$ ($N \ge 3$).

## Main results

- **Boundary vertex-spike supremum on $P_N$.** By strict convexity and Schur-loss monotonicity, $\max_w S_N(w; \alpha, \beta) = \max\{ S_N(M e_1; \alpha, \beta),\; S_N(M e_N; \alpha, \beta) \}$, attained exclusively at a boundary spike.
- **Unique active-core infimum and discrete singleton phase.** The unique minimizer $w_*$ on $P_N$ has a contiguous active plateau core $[l, r]$ outside which $w_*$ vanishes. For $n = r - l + 1 = 1$, a discrete singleton regime $w_i = M$ holds under exact wing-conductance inequalities; for $n \ge 2$, the core weights and minimax value have an exact closed form in terms of $n$, $M$, and the Schur-eliminated wing conductances $a_l, b_r$. The feasibility cells partition $(\alpha, \beta, M) \in \mathbb{R}_{>0}^3$, and the rescaled minimax value converges at rate $O(N^{-2})$ to the continuum Robin minimax constant.
- **Exact minimax on the cycle $C_N$.** On the $N$-vertex cycle ($N \ge 3$), the unique minimizer is uniform ($w_j = M/N$) with $S_* = \coth(Nh/2)/(2\sinh h)$ where $2(\cosh h - 1) = M/N$, and the supremum is attained at any single-site ground with $S_{\max} = 1/M + \lfloor N^2 / 4 \rfloor / N$.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-path-cycle-green-diagonal-minimax.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`Challenge.lean` + full proofs) |
| `code/` | zero-libm C99 certifier, 50-digit Python checks, and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of the C99 certifier, Python checks, boundary scan, Lean build, and checksums |
| `PROVENANCE.md` | how the paper was made and what remains in prose |
| `Makefile` | build and check automation |

## Verification

```
pip install -r code/requirements.txt
make check      # 50-digit mpmath + simplex adversary checks + boundary scan
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan+ASan, FMA=0, selftest)
make figures    # redraws the figures
make pdf        # builds paper and intro PDFs with mdtexpdf
make lean       # builds the Lean 4 project and checks axioms (0 sorry)
```

In `lean/`, `Challenge.lean` holds the 12 theorem statements as `sorry` signature templates whose types and axiom usage (`[propext, Classical.choice, Quot.sound]`) are audited against the full proof library via `lean-challenge-check` and `lake env leanchecker DiscreteGreenMinimax.{Defs,PathCore,CycleAndWings}`. The Lean library verifies the tridiagonal core inverse identity, dual geometric-weight convolution and conditional weighted lower bound, scalar wing-conductance monotonicity and append transitions, Schur-loss monotonicity, and cycle spike and origin-column uniform Green's identities, leaving analytic matrix positivity, strict convexity, free-kernel inversion, continuous branch assembly, and continuum convergence in prose. Note that GCC 13 cross-verification logs in `results/c99_gcc13_*.txt` were captured on GCC 13.3 using the same compiler flags.

## Cite as

Michaël Perreault, *Exact Closed-Form Active-Core Minimax and Vertex-Spike Supremum for the Discrete Green's Diagonal on Finite Paths and Cycles*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
