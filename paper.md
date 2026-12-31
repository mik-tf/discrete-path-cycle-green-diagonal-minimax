---
title: "Exact Closed-Form Active-Core Minimax and Vertex-Spike Supremum for the Discrete Green's Diagonal on Finite Paths and Cycles"
description: "Exact closed-form minimax and supremum solutions for the worst-case Green's diagonal on finite Robin paths and cycles under a nonnegative vertex budget. Boundary vertex spikes maximize the diagonal, while a unique contiguous active core with an exact discrete singleton phase minimizes it and converges quadratically to the continuum limit."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Discrete Green's diagonal minimax"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $L$ be the $N$-vertex path Laplacian ($N \ge 2$) with Robin boundary weights $\alpha, \beta > 0$, and let $w \in \mathbb R_{\ge 0}^N$ satisfy the vertex-budget constraint $\sum_{j=1}^N w_j = M > 0$. We determine the exact global supremum and unique global infimum of the worst-case pointwise Green's diagonal $S_N(w; \alpha, \beta) := \max_{1 \le j \le N} (L + \mathrm{diag}(w))^{-1}_{jj}$, which equals the reciprocal discrete Sobolev constant $\sup_{u \neq 0} \|u\|_\infty^2 / (u^T (L + \mathrm{diag}(w)) u)$. By strict convexity and Schur-loss monotonicity, the global supremum is attained exclusively at one or both of the boundary vertex spikes $M e_1$ or $M e_N$, reducing to a free Robin problem whose argmax may lie in the interior or at either boundary. The unique infimum is characterized in closed form by a contiguous active plateau core $[l, r] \subseteq \{1, \dots, N\}$ outside which $w$ vanishes, featuring an exact discrete singleton phase ($n = r - l + 1 = 1$) absent in the interior of the continuum limit and an explicit quadratic root for $n \ge 2$. The closed feasibility cells cover $(\alpha, \beta, M) \in \mathbb R_{>0}^3$ with disjoint interiors, and under mesh scaling $h = 1/(N-1)$ the rescaled minimax value converges at rate $O(N^{-2})$ to the continuum Robin minimax constant. On the ungrounded cycle $C_N$ ($N \ge 3$), the unique minimizer is uniform while single-site grounding maximizes $S_{C_N}$ at $1/M + \lfloor N^2/4 \rfloor / N$. The core algebraic identities, dual convolution and variational bounds, wing recurrences, and cycle matrix identities are formalised in Lean 4.

**Keywords.** discrete Green's function, effective resistance, minimax optimization, finite paths and cycles, Robin Laplacian, discrete Sobolev constant.

**MSC 2020.** 05C50 (primary); 34B27, 49R05, 90C47 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837450](https://doi.org/10.5281/zenodo.25837450). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Problem formulation {#sec.problem}

Consider an $N$-vertex path $P_N$ ($N \ge 2$) equipped with unit edge conductances and positive boundary conductances $\alpha, \beta > 0$ to ground at vertices $1$ and $N$. Its Robin Laplacian $L = L(\alpha, \beta) \in \mathbb R^{N \times N}$ has diagonal entries $L_{11} = 1 + \alpha$, $L_{NN} = 1 + \beta$, and $L_{jj} = 2$ for $1 < j < N$, off-diagonal entries $L_{j,j\pm 1} = -1$, and zero elsewhere. Given a nonnegative vertex grounding budget $M > 0$, define the budget simplex
$$\Delta_N(M) := \Big\{ w \in \mathbb R_{\ge 0}^N : \sum_{j=1}^N w_j = M \Big\}. \tag{1}$$
For every $w \in \Delta_N(M)$ (and in fact every $w \in \mathbb R_{\ge 0}^N$ since $\alpha, \beta > 0$), the matrix $A(w) := L(\alpha, \beta) + \mathrm{diag}(w)$ is symmetric positive definite and an irreducible Stieltjes matrix, so its Green's matrix $G(w) := A(w)^{-1}$ exists and has strictly positive entries. The worst-case pointwise Green's diagonal (equivalently, the maximum grounded effective resistance to ground or the reciprocal discrete $H^1 \to \ell^\infty$ Sobolev constant) is
$$S_N(w; \alpha, \beta) := \max_{1 \le j \le N} G(w)_{jj} = \sup_{u \in \mathbb R^N \setminus \{0\}} \frac{\|u\|_\infty^2}{u^T (L(\alpha, \beta) + \mathrm{diag}(w)) u}. \tag{2}$$

Similarly, on the ungrounded $N$-vertex cycle $C_N$ ($N \ge 3$) with Laplacian $(L_{C_N})_{jj} = 2$ and $(L_{C_N})_{j,j\pm 1 \bmod N} = -1$, the matrix $L_{C_N} + \mathrm{diag}(w)$ is positive definite for every $w \in \Delta_N(M)$ ($M > 0$), and we set $S_{C_N}(w) := \max_{1 \le j \le N} (L_{C_N} + \mathrm{diag}(w))^{-1}_{jj}$.

To express the exact path solutions, introduce the Schur-eliminated left and right wing conductances at vertex $i \in \{1, \dots, N\}$:
$$a_i := \frac{1}{\frac{1}{\alpha} + i - 1}, \qquad b_i := \frac{1}{\frac{1}{\beta} + N - i}, \tag{3}$$
together with the comparison sentinels $a_0 := +\infty$ and $b_{N+1} := +\infty$. For genuine vertex indices in $\{1, \dots, N\}$, $a_1 = \alpha > a_2 > \dots > a_N > 0$ satisfies $a_i = a_{i-1}/(1 + a_{i-1})$ ($i \ge 2$) and $0 < b_1 < b_2 < \dots < b_N = \beta$ satisfies $b_i = b_{i+1}/(1 + b_{i+1})$ ($i \le N-1$).

## Main theorems {#sec.theorems}

For free Robin parameters $\tilde\alpha, \tilde\beta > 0$, write $S_N^{\mathrm{free}}(\tilde\alpha, \tilde\beta) := S_N(0; \tilde\alpha, \tilde\beta)$ for the maximum free Green's diagonal of $L(\tilde\alpha, \tilde\beta)$.

```{=latex}
\begin{theorem}[Boundary vertex-spike supremum on $P_N$]\label{thm:supremum}
```

Let $N \ge 2$ and $\alpha, \beta, M > 0$. Then the global supremum of $S_N(\cdot; \alpha, \beta)$ over $\Delta_N(M)$ is attained exclusively at one or both of the two boundary vertex spikes $M e_1$ and $M e_N$:
$$\begin{aligned}
\max_{w \in \Delta_N(M)} S_N(w; \alpha, \beta) &= \max\big\{ S_N(M e_1; \alpha, \beta),\; S_N(M e_N; \alpha, \beta) \big\} \\
&= \max\big\{ S_N^{\mathrm{free}}(\alpha + M, \beta),\; S_N^{\mathrm{free}}(\alpha, \beta + M) \big\}.
\end{aligned} \tag{4}$$
Moreover, for any $\tilde\alpha, \tilde\beta > 0$,
$$S_N^{\mathrm{free}}(\tilde\alpha, \tilde\beta) = \max_{1 \le j \le N} \frac{\big(\frac{1}{\tilde\alpha} + j - 1\big)\big(\frac{1}{\tilde\beta} + N - j\big)}{\frac{1}{\tilde\alpha} + \frac{1}{\tilde\beta} + N - 1}, \tag{5}$$
attained at the integer vertex (or adjacent pair) $j \in \{1, \dots, N\}$ nearest to $j_*(\tilde\alpha, \tilde\beta) = \frac{N + 1}{2} + \frac{1}{2}\big(\frac{1}{\tilde\beta} - \frac{1}{\tilde\alpha}\big)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.supremum
label: PROVED
-->

Setting $\delta := \frac{1}{\beta} - \frac{1}{\alpha + M}$, the maximizer(s) of $G(M e_1)_{jj}$ lie strictly in the interior $\{2, \dots, N-1\}$ if and only if $N \ge 3$ and $2 - N < \delta < N - 2$; otherwise $j = 1$ maximizes when $\delta \le 2 - N$ and $j = N$ maximizes when $\delta \ge N - 2$ (with adjacent ties at equality). For example, in the symmetric case $\alpha = \beta = 5$, $N = 5$, $M = 10$, the maximum of $G(M e_1)_{jj}$ occurs at the midpoint $j = 3$ ($1.065625 > G(M e_1)_{55} = 0.190625$), whereas for $N = 5$, $\alpha = M = 0.1$, $\beta = 1$, we have $\delta = -4 \le -3$ and the maximum of $G(M e_1)_{jj}$ occurs at the loaded endpoint $j = 1$ ($2.500000 > G(M e_1)_{55} = 0.900000$; here moving the spike to $M e_N$ yields a strictly larger global supremum $G(M e_N)_{11} > G(M e_1)_{11}$ by Lemma \ref{lem:free_green}).

```{=latex}
\begin{theorem}[Active-core infimum, singleton regime, and partition on $P_N$]\label{thm:infimum}
```

Let $N \ge 2$ and $\alpha, \beta, M > 0$. Then $S_N(\cdot; \alpha, \beta)$ attains a unique global minimum $S_*$ at a unique weight vector $w_* \in \Delta_N(M)$. There exists a contiguous active plateau core $[l, r] \subseteq \{1, \dots, N\}$ of size $n := r - l + 1$ such that $G(w_*)_{jj} = S_*$ for all $j \in [l, r]$, $G(w_*)_{jj} \le S_*$ for all $j \notin [l, r]$, and $w_{*, j} = 0$ for all $j \notin [l, r]$, given explicitly in two regimes:

1. **Discrete singleton regime ($n = 1$, $l = r = i$).** We have $w_{*, i} = M$, $T := M + a_i + b_i$, and $S_* = 1/T$, valid if and only if $T \le d(2 + d)/(1 + d)$ (equivalently $M + a_i \le b_{i+1}$ and $M + b_i \le a_{i-1}$, interpreting unavailable sentinels $a_0 = b_{N+1} = +\infty$ as vacuous) for each available adjacent wing conductance $d \in \{a_{i-1} \text{ if } i > 1,\; b_{i+1} \text{ if } i < N\}$.
2. **Multi-site active-core regime ($n \ge 2$).** Setting $a := a_l$, $b := b_r$, and $B := M + a + b$, let
$$t := \frac{B - 2 + \sqrt{(2 - B)^2 + 4 n B}}{2 n}, \qquad h := \log(1 + t). \tag{6}$$
Then
$$S_* = \frac{1 + t}{t(2 + t)} = \frac{1}{2 \sinh h}, \qquad G(w_*)_{ij} = S_* (1 + t)^{-|i - j|} \quad (l \le i, j \le r), \tag{7}$$
and
$$w_{*, l} = t - a, \qquad w_{*, r} = t - b, \qquad w_{*, j} = \frac{t^2}{1 + t} = 2(\cosh h - 1) \quad (l < j < r), \tag{8}$$
valid if and only if $t \ge \max(a, b)$, $t \le a_{l-1}$ (if $l > 1$), and $t \le b_{r+1}$ (if $r < N$).

Furthermore, the $N(N+1)/2$ closed feasibility cells cover $(\alpha, \beta, M) \in \mathbb R_{>0}^3$ with disjoint interiors (every parameter triple yields the unique optimal pair $(w_*, S_*)$, and at boundary ties all feasible cores yield the same $w_*$ and $S_*$). Under the continuum mesh scaling $h_{\mathrm{grid}} = 1/(N - 1)$, $\alpha = \gamma_0 h_{\mathrm{grid}}$, $\beta = \gamma_1 h_{\mathrm{grid}}$, and $M = M_{\mathrm{cont}} h_{\mathrm{grid}}$ with fixed $\gamma_0, \gamma_1, M_{\mathrm{cont}} > 0$, we have $|h_{\mathrm{grid}} S_N^* - S_{\mathrm{cont}}^*| = O(N^{-2})$ as $N \to \infty$, where $S_{\mathrm{cont}}^*$ is the continuum Robin Green's diagonal minimax constant on $[0, 1]$ defined in Section \ref{sec.infimum}.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.infimum
label: PROVED
-->

Unlike the continuum interval $[0, 1]$, where an interior optimal measure cannot be a pure Dirac mass for any positive budget $M_{\mathrm{cont}} > 0$, every path $P_N$ with a strict interior free maximum $i_0$ exhibits a non-degenerate positive budget window $0 < M \le \min(a_{i_0-1} - b_{i_0},\; b_{i_0+1} - a_{i_0})$ in which the interior singleton $w_* = M e_{i_0}$ is uniquely optimal.

```{=latex}
\begin{theorem}[Exact minimax on the cycle $C_N$]\label{thm:cycle}
```

Let $N \ge 3$ and $M > 0$. On the ungrounded cycle $C_N$:

1. The unique minimizer of $S_{C_N}(w)$ over $\Delta_N(M)$ is the uniform allocation $w_{*, j} = M/N$ for all $j$, with exact minimax value
$$S_*^{C_N}(M) = \frac{\coth(N h / 2)}{2 \sinh h} = \frac{r(1 + r^N)}{(1 - r^2)(1 - r^N)}, \tag{9}$$
where $2(\cosh h - 1) = M/N$ and $r = e^{-h} = 1/(1 + t)$ with $t = \frac{M/N + \sqrt{(M/N)^2 + 4 M/N}}{2}$.
2. The global supremum of $S_{C_N}(w)$ over $\Delta_N(M)$ is attained exclusively at the $N$ single-site grounds $w = M e_i$, with exact value
$$S_{\max}^{C_N}(M) = \frac{1}{M} + \frac{\lfloor N^2 / 4 \rfloor}{N}. \tag{10}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.cycle
label: PROVED
-->

## Relation to prior work {#sec.prior}

In the graph optimization literature, Ghosh, Boyd, and Saberi [GBS08] formulated the minimization of total unordered pair effective resistance $N\,\mathrm{tr}(L^\dagger)$ over edge conductances as a semidefinite program; in [GBS08, Sections 2.4, 2.5, and 8], they further observed that adding a ground node converts node-to-ground resistances into diagonal entries of $(L + \mathrm{diag}(w))^{-1}$ and that general monotone convex resistance objectives, including worst-case pair resistance, fit within the same convex framework, without solving for closed-form active-core vertex-grounding allocations. Boyd, Diaconis, and Xiao [BDX04] optimized Markov chain mixing rates via convex programming, and Ellens, Spieksma, Van Mieghem, Jamakovic, and Kooij [ESVK11] studied global Kirchhoff indices and edge additions. On the potential-theoretic side, Klein and Randić [KR93] introduced resistance distance on fixed graphs (yielding the parallel-arc effective resistance $j(N-j)/N$ on $C_N$, from which our single-spike formula (10) follows directly by series addition, without analyzing minimax optimality), Bendito, Carmona, and Encinas [BCE00] solved self-adjoint boundary value problems on networks using equilibrium measures, Chung and Yau [CY00] computed explicit discrete Green's functions on fixed-potential paths, cycles, and regular graphs without vertex-grounding optimization or boundaryless-to-Robin minimax partitions, and Nachmias and Peres [NP25] surveyed potential theory on infinite recurrent networks.

Whereas [GBS08] establishes general convex duality for edge-conductance design and [CY00, KR93] determine Green's kernels and resistances on fixed graphs, the present paper derives the explicit closed-form active-core partition, discrete singleton phase thresholds, exclusive boundary-spike supremum, quadratic continuum convergence rate, and cycle minimax formulas for vertex grounding on $P_N$ and $C_N$. A literature search via `lit-check` on 30 December 2026 completed cleanly across arXiv, OpenAlex, Crossref, GitHub, and Hexagon for 2020 to 2026 and partially across Zenodo (where two of three queries terminated with HTTP `IncompleteRead` errors and only the returned records were screened manually), with MathSciNet and Google Scholar not queried; within those searched records and the consulted adjacent works above, no prior closed-form counterparts were found.

# Variational structure and supremum on the path {#sec.supremum}

We first verify the variational identity in (2) and the strict convexity of $w \mapsto G(w)_{jj}$. For any vector $u \in \mathbb R^N \setminus \{0\}$, pick an index $j$ with $|u_j| = \|u\|_\infty$. Writing $u_j = e_j^T u = (G(w) e_j)^T A(w) u$, the Cauchy-Schwarz inequality in the inner product $\langle x, y \rangle_{A(w)} := x^T A(w) y$ gives
$$\|u\|_\infty^2 = u_j^2 \le \big( (G(w) e_j)^T A(w) (G(w) e_j) \big) \big( u^T A(w) u \big) = G(w)_{jj} \, (u^T A(w) u),$$
with equality when $u = G(w) e_j$. Indeed, for any $k \neq j$, $(A(w) G(w) e_j)_k = 0$ and the off-diagonal entries of $A(w)$ are nonpositive while its row sums are nonnegative (and positive at $1$ and $N$), so a positive maximum away from $j$ would force zero grounding and equal values at all neighbors, propagating to $j$. By the discrete maximum principle $G(w)_{kj} \le G(w)_{jj}$ for all $k$, giving $\|G(w) e_j\|_\infty = G(w)_{jj}$. Taking the supremum over $u \neq 0$ yields (2).

```{=latex}
\begin{lemma}[Strict convexity of pointwise Green's diagonals]\label{lem:strict_convex}
```

For every $w \in \mathbb R_{\ge 0}^N$ and every $j \in \{1, \dots, N\}$, all entries of $G(w)$ are strictly positive, and the map $w \mapsto G(w)_{jj}$ is strictly convex on $\mathbb R_{\ge 0}^N$. Consequently, $w \mapsto S_N(w; \alpha, \beta)$ is strictly convex on $\Delta_N(M)$, admits a unique global minimizer on $\Delta_N(M)$, and attains its global maximum on $\Delta_N(M)$ only at extreme points $M e_i$ ($i \in \{1, \dots, N\}$).

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.strict_convex
label: PROVED
-->

*Proof.* Since $\alpha, \beta > 0$ and $w \ge 0$, $A(w) = L(\alpha, \beta) + \mathrm{diag}(w)$ is an irreducible Stieltjes matrix (symmetric positive definite Z-matrix), so $G(w) = A(w)^{-1}$ has strictly positive entries throughout. For any direction $v \in \mathbb R^N \setminus \{0\}$, differentiating $A(w) G(w) = I$ twice yields $D G(w)[v] = -G(w) \mathrm{diag}(v) G(w)$ and
$$D^2 G(w)[v, v]_{jj} = 2 \big( G(w) \mathrm{diag}(v) G(w) \mathrm{diag}(v) G(w) \big)_{jj} = 2 z^T G(w) z, \qquad z := \mathrm{diag}(v) G(w) e_j.$$
Because $v \neq 0$ and $G(w)_{pj} > 0$ for every $p$, we have $z \neq 0$. Since $G(w)$ is positive definite, $2 z^T G(w) z > 0$. Thus every $w \mapsto G(w)_{jj}$ is strictly convex, and their pointwise maximum $S_N(w)$ is strictly convex on the compact simplex $\Delta_N(M)$. A continuous strictly convex function on a compact convex polytope has a unique minimum, and any maximizer must be an extreme point $M e_i$ of $\Delta_N(M)$. $\square$

To compare the $N$ vertex spikes $M e_1, \dots, M e_N$, we evaluate the free Green's matrix $G^{\mathrm{free}} = L(\alpha, \beta)^{-1}$ explicitly.

```{=latex}
\begin{lemma}[Free Green's matrix and Schur-loss monotonicity]\label{lem:free_green}
```

Set $X_i := \frac{1}{\alpha} + i - 1$ for $1 \le i \le N$, $D := X_N + \frac{1}{\beta} = \frac{1}{\alpha} + \frac{1}{\beta} + N - 1$, and $Y_i := D - X_i = \frac{1}{\beta} + N - i$. Then for $1 \le i \le j \le N$,
$$G^{\mathrm{free}}_{ij} = \frac{X_i Y_j}{D}, \qquad G^{\mathrm{free}}_{ii} = \frac{1}{a_i + b_i}. \tag{11}$$
Moreover, for any fixed $j \in \{1, \dots, N\}$ and $M > 0$, the Sherman-Morrison Schur loss
$$\Lambda_j(i) := \frac{(G^{\mathrm{free}}_{ij})^2}{\frac{1}{M} + G^{\mathrm{free}}_{ii}}$$
is strictly increasing in $i$ on $\{1, \dots, j\}$ and strictly decreasing in $i$ on $\{j, \dots, N\}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.free_green
label: PROVED
-->

*Proof.* Direct substitution shows $(L(\alpha, \beta) G^{\mathrm{free}})_{ik} = \delta_{ik}$: at $i = 1$, $(1 + \alpha) X_1 - X_2 = (1 + \alpha)/\alpha - (1/\alpha + 1) = 0$ cancels off-diagonal columns while $(1+\alpha) X_1 Y_1 - X_1 Y_2 = X_1(\alpha Y_1 + 1) = \alpha X_1 (Y_1 + 1/\alpha) = D$; at interior rows $1 < i < N$, linearity of $X_i$ and $Y_i$ gives $2 X_i - X_{i-1} - X_{i+1} = 0$ and $(X_i - X_{i-1}) Y_i + X_i (Y_i - Y_{i+1}) = Y_i + X_i = D$; row $N$ follows symmetrically (including at $N = 2$). Since $1/a_i = X_i$ and $1/b_i = Y_i$, we have $G^{\mathrm{free}}_{ii} = X_i Y_i / (X_i + Y_i) = 1/(a_i + b_i)$.

For $1 \le i \le j$, substituting (11) gives
$$\frac{1}{\Lambda_j(i)} = \frac{D^2}{Y_j^2} \left( \frac{1}{M X_i^2} + \frac{D - X_i}{D X_i} \right) = \frac{D^2}{Y_j^2} \left( \frac{1}{M X_i^2} + \frac{1}{X_i} - \frac{1}{D} \right).$$
Because $0 < X_1 < X_2 < \dots < X_j < D$, both $1/(M X_i^2)$ and $1/X_i$ strictly decrease with $i$, so $\Lambda_j(i)$ strictly increases on $\{1, \dots, j\}$. Symmetrically, on $\{j, \dots, N\}$, $\Lambda_j(i)^{-1} = \frac{D^2}{X_j^2}\big(\frac{1}{M Y_i^2} + \frac{1}{Y_i} - \frac{1}{D}\big)$ strictly increases as $Y_i$ decreases, so $\Lambda_j(i)$ strictly decreases on $\{j, \dots, N\}$. $\square$

*Proof of Theorem \ref{thm:supremum}.* By Lemma \ref{lem:strict_convex}, any maximizer of $S_N$ over $\Delta_N(M)$ is a vertex spike $M e_i$. By the Sherman-Morrison formula, $G(M e_i)_{jj} = G^{\mathrm{free}}_{jj} - \Lambda_j(i)$. By Lemma \ref{lem:free_green}, for every $j \in \{1, \dots, N\}$ and every interior spike $i \in \{2, \dots, N-1\}$ (when $N \ge 3$),
$$G(M e_i)_{jj} < \max\big\{ G(M e_1)_{jj},\; G(M e_N)_{jj} \big\} \le \max\big\{ S_N(M e_1; \alpha, \beta),\; S_N(M e_N; \alpha, \beta) \big\}.$$
Thus no interior spike can attain the maximum, proving (4) and showing that $M e_1$ and $M e_N$ are the only possible maximizers. Since $L(\alpha, \beta) + \mathrm{diag}(M e_1) = L(\alpha + M, \beta)$ and $L(\alpha, \beta) + \mathrm{diag}(M e_N) = L(\alpha, \beta + M)$, formula (5) follows from (11) with $\tilde X_j = 1/\tilde\alpha + j - 1$ and $\tilde Y_j = 1/\tilde\beta + N - j$: the numerator $\tilde X_j (\tilde D - \tilde X_j)$ is a strictly concave quadratic in $j$ centered at $j_*(\tilde\alpha, \tilde\beta)$, so its maximum over $\{1, \dots, N\}$ occurs at the nearest integer(s) to $j_*$. $\square$

# Active-core infimum, partition, and continuum limit {#sec.infimum}

We now prove Theorem \ref{thm:infimum} through three structural lemmas (Schur elimination on unloaded wings, explicit tridiagonal core inversion, and dual geometric-weight optimality) followed by the constructive partition proposition, the continuum optimizer lemma, and the quadratic convergence proposition.

```{=latex}
\begin{lemma}[Schur elimination and wing monotonicity]\label{lem:schur_wings}
```

Suppose $w \in \Delta_N(M)$ vanishes outside $[l, r] \subseteq \{1, \dots, N\}$. Then the $(l, \dots, r)$ block of $(L(\alpha, \beta) + \mathrm{diag}(w))^{-1}$ equals $(L_{[l, r]}(a_l, b_r) + \mathrm{diag}(w_l, \dots, w_r))^{-1}$, where $L_{[l, r]}(a_l, b_r)$ is the $n$-vertex Robin path Laplacian ($n = r - l + 1$) with boundary weights $a_l, b_r$ (and diagonal $a_l + b_l$ when $n = 1$). Furthermore, for any $j < l$ we have
$$G(w)_{jj} = \frac{1}{1 + a_j} + \frac{G(w)_{j+1, j+1}}{(1 + a_j)^2}, \qquad G(w)_{ij} = \frac{X_j}{X_l} G(w)_{il} \quad (i \in [l, r],\; j < l), \tag{12}$$
with symmetric identities for $j > r$ with $b_j$ and $Y_j / Y_r$. If $G(w)_{ll} = S_*$ and $G(w)_{l-1, l-1} \le S_*$ (when $l > 1$), then $G(w)_{jj} < S_*$ for all $j \le l - 2$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.schur_wings
label: PROVED
-->

*Proof.* Eliminating vertex $1$ (where $w_1 = 0$) from $L(\alpha, \beta) + \mathrm{diag}(w)$ subtracts $1/(1 + \alpha) = 1 - a_2$ from the diagonal entry at vertex $2$, changing the free base $2$ to $1 + a_2$ (or changing $1 + \beta$ to $a_2 + \beta$ when $N = 2$). Inductively eliminating $\{1, \dots, l - 1\}$ yields effective left boundary conductance $a_l$ at vertex $l$, and eliminating $\{r + 1, \dots, N\}$ yields effective right boundary conductance $b_r$ at vertex $r$. For $j < l$, after eliminating $\{1, \dots, j - 1\}$, the reduced $2 \times 2$ coupling between $j$ and the Schur complement of $\{j+1, \dots, N\}$ has $(1 + a_j)$ at $(j, j)$ and $-1$ on the off-diagonal; solving $(L + \mathrm{diag}(w)) G e_j = e_j$ via reduced row $j$ on column $j + 1$ gives $G_{j, j+1} = G_{j+1, j+1}/(1 + a_j)$ (with $G_{j+1, j} = G_{j, j+1}$ by symmetry), and reduced row $j$ on column $j$ gives $(1 + a_j) G_{jj} - G_{j, j+1} = 1$, which is the first equality in (12). The proportionality $G_{ij} = (X_j / X_l) G_{il}$ holds because $(L(\alpha, \beta) G e_i)_k = 0$ for all $1 \le k < l$ and $X_k$ is the unique (up to scaling) solution of the left-wing recurrence $(1 + \alpha) u_1 - u_2 = 0$, $2 u_k - u_{k-1} - u_{k+1} = 0$.

Finally, if $l > 1$ and $G_{l-1, l-1} \le S_*$, note that $G_{l-1, l-1} = \frac{1}{1 + a_{l-1}} + \frac{S_*}{(1 + a_{l-1})^2} \le S_*$. Because $a_j > a_{l-1}$ for every $j \le l - 2$, induction downward from $j = l - 2$ to $1$ gives
$$G_{jj} = \frac{1}{1 + a_j} + \frac{G_{j+1, j+1}}{(1 + a_j)^2} \le \frac{1}{1 + a_j} + \frac{S_*}{(1 + a_j)^2} < \frac{1}{1 + a_{l-1}} + \frac{S_*}{(1 + a_{l-1})^2} \le S_*. \quad \square$$

```{=latex}
\begin{lemma}[Exact tridiagonal core inverse]\label{lem:core_inverse}
```

Let $n \ge 2$, $a, b, t > 0$, and define $S_* := \frac{1 + t}{t(2 + t)}$, $w_l := t - a$, $w_r := t - b$, and $w_j := \frac{t^2}{1 + t}$ for $l < j < r$. Then $(L_{[l, r]}(a, b) + \mathrm{diag}(w_l, \dots, w_r)) G_{\mathrm{core}} = I_n$, where $(G_{\mathrm{core}})_{ij} := S_* (1 + t)^{-|i - j|}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.core_inverse
label: PROVED
-->

*Proof.* Set $\rho := (1 + t)^{-1}$. At row $l$, the diagonal entry of $L_{[l, r]}(a, b) + \mathrm{diag}(w)$ is $1 + a + (t - a) = 1 + t = \rho^{-1}$. For column $k = l$, $\rho^{-1} S_* - S_* \rho = S_* \frac{(1+t)^2 - 1}{1+t} = 1$; for column $k > l$, $\rho^{-1} S_* \rho^{k - l} - S_* \rho^{k - l - 1} = 0$. At any interior row $l < i < r$, the diagonal entry is $2 + t^2/(1 + t) = \rho + \rho^{-1}$. For $k = i$, $(\rho + \rho^{-1}) S_* - 2 S_* \rho = S_*(\rho^{-1} - \rho) = 1$; for $k \neq i$, $(\rho + \rho^{-1}) \rho^{|i-k|} - \rho^{|i-k|-1} - \rho^{|i-k|+1} = 0$. Row $r$ follows symmetrically (including at $n = 2$). $\square$

```{=latex}
\begin{lemma}[Dual geometric-weight optimality]\label{lem:dual_weights}
```

Let $w_* \in \Delta_N(M)$ vanish outside $[l, r]$ and satisfy the active-core formulas and feasibility conditions of Theorem \ref{thm:infimum} (either $n = 1$ or $n \ge 2$). Then $G(w_*)_{jj} = S_*$ for all $j \in [l, r]$, $G(w_*)_{jj} \le S_*$ for all $j \notin [l, r]$, and there exists a probability vector $\nu \in \mathbb R_{\ge 0}^N$ supported on $[l, r]$ such that $F(k) := \sum_{i=l}^r \nu_i G(w_*)_{ik}^2$ satisfies $F(k) = F_{\mathrm{core}}$ for all $k \in [l, r]$ and $F(k) < F_{\mathrm{core}}$ for all $k \notin [l, r]$. Consequently, $w_*$ is the unique global minimizer of $S_N(\cdot; \alpha, \beta)$ on $\Delta_N(M)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.dual_weights
label: PROVED
-->

*Proof of Lemma \ref{lem:dual_weights}.* First check the primal bounds $G(w_*)_{jj} \le S_*$ outside $[l, r]$. In the singleton case $n = 1$ ($l = r = i$), Lemma \ref{lem:schur_wings} gives $G(w_*)_{ii} = 1/(M + a_i + b_i) = 1/T = S_*$. For $i > 1$, the condition $G(w_*)_{i-1, i-1} = \frac{1}{1 + a_{i-1}} + \frac{S_*}{(1 + a_{i-1})^2} \le S_*$ rearranges to $T = 1/S_* \le a_{i-1}(2 + a_{i-1})/(1 + a_{i-1}) = a_{i-1} + a_i$ (since $a_i = a_{i-1}/(1 + a_{i-1})$), which is $M + b_i \le a_{i-1}$; by Lemma \ref{lem:schur_wings}, $G(w_*)_{jj} < S_*$ for all $j \le i - 2$, and symmetrically on the right wing. In the multi-site case $n \ge 2$, Lemma \ref{lem:core_inverse} gives $G(w_*)_{ij} = S_*(1 + t)^{-|i-j|}$ on $[l, r]$ (note $2t + (n-2)\frac{t^2}{1+t} = B \iff n t^2 + (2 - B) t - B = 0$, so $w_*$ sums to $M$ and $w_{*,l}, w_{*,r} \ge 0$ iff $t \ge \max(a_l, b_r)$). At $j = l - 1$, $G(w_*)_{l-1, l-1} \le S_*$ is equivalent to $\frac{t(2+t)}{1+t} \le \frac{a_{l-1}(2+a_{l-1})}{1+a_{l-1}}$, i.e., $t \le a_{l-1}$ since $x \mapsto x(2+x)/(1+x)$ is strictly increasing on $(0, \infty)$; Lemma \ref{lem:schur_wings} then bounds all $j \le l - 2$, and symmetrically on the right wing.

For the dual weights $\nu$: when $n = 1$, take $\nu_i = 1$, so $F(k) = G(w_*)_{ik}^2$. By (12), $G(w_*)_{ik} = (X_k / X_i) S_* < S_*$ for $k < i$ and $(Y_k / Y_i) S_* < S_*$ for $k > i$, so $F(k) < S_*^2 = F(i)$ outside $i$. When $n \ge 2$, set $q := (1 + t)^{-2} \in (0, 1)$ and define unnormalized weights $\tilde\nu_l = \tilde\nu_r = 1$ and $\tilde\nu_i = 1 - q$ for $l < i < r$, normalized by $Z := 2 + (n - 2)(1 - q)$. For $l < k < r$, geometric telescoping yields
$$\sum_{i=l}^r \tilde\nu_i q^{|i - k|} = q^{k-l} + (1 - q)\!\left(\sum_{s=1}^{k-l-1} q^s + 1 + \sum_{s=1}^{r-k-1} q^s\right)\! + q^{r-k} = 1 + q,$$
while at $k = l$ (and symmetrically at $k = r$),
$$\sum_{i=l}^r \tilde\nu_i q^{|i - l|} = 1 + (1 - q)\sum_{s=1}^{n-2} q^s + q^{n-1} = 1 + (q - q^{n-1}) + q^{n-1} = 1 + q,$$
which also holds directly at $n = 2$ since the middle sum is empty. Hence $F(k) = F_{\mathrm{core}} := S_*^2 (1 + q) / Z$ on $[l, r]$. For $k < l$, (12) gives $G(w_*)_{ik} = (X_k / X_l) G(w_*)_{il}$ for every $i \in [l, r]$, so $F(k) = (X_k / X_l)^2 F(l) < F_{\mathrm{core}}$; symmetrically $F(k) = (Y_k / Y_r)^2 F(r) < F_{\mathrm{core}}$ for $k > r$.

Finally, for any $w \in \Delta_N(M)$, convexity of $w \mapsto G(w)_{ii}$ gives $G(w)_{ii} \ge S_* - \sum_{k=1}^N G(w_*)_{ik}^2 (w_k - w_{*, k})$ for every $i \in [l, r]$. Averaging against $\nu$ yields
$$S_N(w; \alpha, \beta) \ge \sum_{i=l}^r \nu_i G(w)_{ii} \ge S_* - \sum_{k=1}^N F(k)(w_k - w_{*, k}) = S_* + \sum_{k \notin [l, r]} (F_{\mathrm{core}} - F(k)) w_k \ge S_*.$$
By strict convexity (Lemma \ref{lem:strict_convex}), $w_*$ is the unique global minimizer. $\square$

```{=latex}
\begin{proposition}[Constructive partition of $(\alpha, \beta, M) \in \mathbb R_{>0}^3$]\label{prop:partition}
```

For every $(\alpha, \beta, M) \in \mathbb R_{>0}^3$, at least one active core $[l, r]$ satisfies the feasibility conditions of Theorem \ref{thm:infimum}; any two feasible cores produce the exact same minimizer $w_*$ and optimal value $S_*$, and the interiors of the $N(N + 1)/2$ feasibility cells are pairwise disjoint.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.partition
label: PROVED
-->

*Proof of Proposition \ref{prop:partition}.* Fix $\alpha, \beta > 0$ and track $M$ from $0$ upward, using the sentinels $a_0 = b_{N+1} = +\infty$. At $M = 0$, the free diagonal $G^{\mathrm{free}}_{ii} = 1/(a_i + b_i)$ is maximized where $a_i + b_i$ is minimized. Because $i \mapsto a_i + b_i$ is strictly convex in $i$, its minimum is either a unique singleton $\{i_0\}$ or an adjacent pair $\{i_0, i_0 + 1\}$. In the singleton case, for every available neighbor, $a_{i_0} + b_{i_0} < a_{i_0 - 1} + b_{i_0 - 1}$ and $a_{i_0} + b_{i_0} < a_{i_0 + 1} + b_{i_0 + 1}$ simplify via $a_{i_0} < a_{i_0-1}$ and $b_{i_0} < b_{i_0+1}$ (using strict increase of $p(d) = d^2/(1+d)$ on $(0, \infty)$) to $b_{i_0} < a_{i_0 - 1}$ (when $i_0 > 1$) and $a_{i_0} < b_{i_0 + 1}$ (when $i_0 < N$), so $[i_0, i_0]$ is feasible on $(0, M_1]$ where $M_1 = \min(a_{i_0 - 1} - b_{i_0},\; b_{i_0 + 1} - a_{i_0}) > 0$; in the adjacent-tie case, $a_{i_0} = b_{i_0 + 1}$, so $[i_0, i_0 + 1]$ is feasible for all small $M > 0$ with $t(M) > \max(a_{i_0}, b_{i_0+1})$.

At a singleton threshold $M_1$, say $M_1 + a_i = b_{i+1}$ with $M_1 + b_i \le a_{i-1}$ (equivalently $f(t) = M_1 + a_i + b_i \le f(a_{i-1})$ when $i > 1$, where $f(d) := d + d/(1+d)$ is strictly increasing), the $n = 2$ quadratic on $[i, i + 1]$ has $B = M_1 + a_i + b_{i+1} = 2 b_{i+1}$, whose positive root is $t = b_{i+1} \ge a_i$ (and symmetrically if $M_1 + b_i = a_{i-1}$ with $M_1 + a_i \le b_{i+1}$); if $M_1 + b_i = a_{i-1}$ holds simultaneously, then $f(a_{i-1}) = a_{i-1} + a_i = b_{i+1} + b_i = f(b_{i+1})$ forces $a_{i-1} = b_{i+1} = t_0$ (by injectivity of $f$) and $M_1 = t_0^2/(1 + t_0)$, solving the $n = 3$ equation on $[i-1, i+1]$ at $t = t_0$ with $w_{i-1} = w_{i+1} = 0$. Inductively, on any multi-site core $[l, r]$, $t(M)$ increases continuously to $\infty$ as $M \to \infty$ (since the mass function $2t + (n-2)p(t)$ has positive derivative $2 + (n-2)p'(t) > 0$). Whenever $t(M)$ hits $a_{l-1}$ (or $b_{r+1}$, or both), the identity $a_l = a_{l-1}/(1 + a_{l-1})$ gives
$$2 t + (n - 2)\frac{t^2}{1 + t} - a_l = 2 t + (n - 1)\frac{t^2}{1 + t} - a_{l-1}, \qquad t - a_l = \frac{t^2}{1 + t},$$
so the enlarged core $[l - 1, r]$ (or $[l, r + 1]$, or $[l - 1, r + 1]$) is feasible at $M$ with identical $t$, $S_*$, and weights $w_*$ (the newly added endpoint receiving zero weight). Appending all simultaneous ties at each step yields strictly larger remaining exterior thresholds, and because the full core $[1, N]$ has no upper threshold on $t$, this continuous branch covers all $M \in (0, \infty)$. By Lemma \ref{lem:dual_weights} and Lemma \ref{lem:strict_convex}, any feasible core gives the unique minimizer $w_*$, so distinct cores can overlap only on boundary ties where $w_*$ vanishes at the differing endpoint(s). $\square$

Figure \ref{fig:profiles} illustrates Theorem \ref{thm:infimum} on an asymmetric eight-vertex path ($\alpha = 0.3$, $\beta = 1.2$): as the budget $M$ increases from $0.05$ to $3.00$, the active core expands from $[3, 4]$ through $[1, 6]$ to $[1, 7]$, with constant interior core weights $w_{*, j} = t^2 / (1 + t)$ and an exact diagonal plateau at $S_*$.

![Optimal weight profiles $w_{*,j}$ (left) and resulting Green's diagonals $G_{jj}(w_*)$ (right) on $P_8$ with $\alpha = 0.3$, $\beta = 1.2$ at budgets $M = 0.05, 0.60, 3.00$. Each active core $[l, r]$ exhibits constant interior weights and a flat diagonal plateau at $S_*$.\label{fig:profiles}](figures/fig1_active_core_profiles.png){width=96%}

<!-- audio-description
Figure 1 has two side-by-side panels for the 8-vertex path with alpha = 0.3 and beta = 1.2. The left panel plots the optimal weight w_{*,j} against vertex index j = 1 to 8 for M = 0.05 (blue circles, active on [3, 4]), M = 0.60 (green dashed squares, active on [1, 6] with flat interior plateau near 0.114 on vertices 2 to 5), and M = 3.00 (red triangles, active on [1, 7] with boundary spike 0.585 at j = 1, flat interior plateau 0.415 on vertices 2 to 6, boundary value 0.339 at j = 7, and 0 at j = 8). The right panel plots G_{jj}(w_*) against j = 1 to 8, showing each curve attaining a flat horizontal plateau at S_* = 2.475, 1.462, and 0.739 on its active core and falling strictly below S_* on the unloaded wing vertices.
-->

To establish the continuum convergence rate in Theorem \ref{thm:infimum}, we first give a self-contained characterization of the continuum Robin minimax problem on $[0, 1]$. Fix continuum Robin parameters $\gamma_0, \gamma_1 > 0$ and budget $m := M_{\mathrm{cont}} > 0$, and let $\mathcal M_+(m)$ be the set of nonnegative finite Borel measures $\mu$ on $[0, 1]$ (possibly with atoms at $0$ and $1$) satisfying $\mu([0, 1]) = m$. For each $\mu \in \mathcal M_+(m)$, the symmetric bilinear form on $H^1(0, 1)$,
$$\mathcal E_\mu(u, v) := \int_0^1 u'(x) v'(x)\,dx + \gamma_0 u(0) v(0) + \gamma_1 u(1) v(1) + \int_{[0, 1]} u(x) v(x)\,d\mu(x),$$
is bounded and coercive on $H^1(0, 1) \hookrightarrow C([0, 1])$ because $\gamma_0, \gamma_1 > 0$, with $|u(x) - u(y)| \le |x - y|^{1/2} \|u'\|_2$. By Riesz representation, there is a unique bounded, jointly continuous symmetric Green's kernel $G_\mu^{\mathrm{cont}}(x, y)$ satisfying $\mathcal E_\mu(G_\mu^{\mathrm{cont}}(x, \cdot), u) = u(x)$ for all $u \in H^1(0, 1)$, with $G_\mu^{\mathrm{cont}}(x, x) = \sup_{u \in H^1(0, 1)} (2 u(x) - \mathcal E_\mu(u, u))$ and worst-case diagonal $S_{\mathrm{cont}}(\mu) := \max_{x \in [0, 1]} G_\mu^{\mathrm{cont}}(x, x)$. Set $S_{\mathrm{cont}}^* := \inf_{\mu \in \mathcal M_+(m)} S_{\mathrm{cont}}(\mu)$, and define the continuum wing conductances
$$A(x) := \frac{1}{x + \frac{1}{\gamma_0}}, \qquad B(y) := \frac{1}{1 - y + \frac{1}{\gamma_1}} \qquad (x, y \in [0, 1]).$$

```{=latex}
\begin{lemma}[Continuum Robin Green's diagonal minimax]\label{lem:continuum_opt}
```

For every $\gamma_0, \gamma_1, m > 0$, $S_{\mathrm{cont}}(\mu)$ attains its global minimum $S_{\mathrm{cont}}^*$ at a unique measure $\mu_* \in \mathcal M_+(m)$:

1. If $m + \gamma_0 \le B(0)$, then $\mu_* = m \delta_0$ and $S_{\mathrm{cont}}^* = 1/(m + \gamma_0 + B(0))$. Symmetrically, if $m + \gamma_1 \le A(1)$, then $\mu_* = m \delta_1$ and $S_{\mathrm{cont}}^* = 1/(m + \gamma_1 + A(1))$.
2. If $m + \gamma_0 > B(0)$ and $m + \gamma_1 > A(1)$, define $X(k) := \max(0, \frac{1}{k} - \frac{1}{\gamma_0})$, $Y(k) := \min(1, 1 + \frac{1}{\gamma_1} - \frac{1}{k})$, and
$$H(k) := 2 k + (Y(k) - X(k)) k^2 - A(X(k)) - B(Y(k)). \tag{13}$$
There is a unique $k_* > 0$ with $X_* := X(k_*) < Y_* := Y(k_*)$ such that $H(k_*) = m$; moreover, $S_{\mathrm{cont}}^* = \frac{1}{2 k_*}$ and
$$\mu_* = k_*^2 \mathbf 1_{[X_*, Y_*]}\,dx + (k_* - A(X_*))\delta_{X_*} + (k_* - B(Y_*))\delta_{Y_*}. \tag{14}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.continuum_opt
label: PROVED
-->

*Proof of Lemma \ref{lem:continuum_opt}.* First note that $B(0) = (1 + 1/\gamma_1)^{-1} < \gamma_1$ and $A(1) = (1 + 1/\gamma_0)^{-1} < \gamma_0$, so the two singleton regimes in part 1 are mutually exclusive (if $m + \gamma_0 \le B(0)$ then $\gamma_0 < \gamma_1$ and $m + \gamma_1 > \gamma_0 > A(1)$). Under $\mu_* = m \delta_0$, $G_{\mu_*}^{\mathrm{cont}}$ is the free Robin Green's function with left weight $\gamma_0 + m$, whose diagonal $G_{\mu_*}^{\mathrm{cont}}(x, x) = \frac{(x + 1/(\gamma_0 + m))(1 - x + 1/\gamma_1)}{1 + 1/(\gamma_0 + m) + 1/\gamma_1}$ is strictly decreasing on $[0, 1]$ when $\gamma_0 + m \le B(0)$, peaking uniquely at $x = 0$ with value $1/(m + \gamma_0 + B(0))$. For any $\mu \in \mathcal M_+(m)$, testing $G_\mu^{\mathrm{cont}}(x, x) = \sup_u (2 u(x) - \mathcal E_\mu(u, u))$ with $u = G_{\mu_*}^{\mathrm{cont}}(x, \cdot)$ gives the tangent inequality
$$G_\mu^{\mathrm{cont}}(x, x) \ge G_{\mu_*}^{\mathrm{cont}}(x, x) - \int_{[0, 1]} G_{\mu_*}^{\mathrm{cont}}(x, y)^2\,d(\mu - \mu_*)(y). \tag{15}$$
Taking $x = 0$ (dual measure $\nu = \delta_0$), since $y \mapsto G_{\mu_*}^{\mathrm{cont}}(0, y)^2$ attains its maximum strictly at $y = 0$, (15) yields $S_{\mathrm{cont}}(\mu) \ge G_\mu^{\mathrm{cont}}(0, 0) \ge S_{\mathrm{cont}}^*$. If equality holds, then $u = G_{\mu_*}^{\mathrm{cont}}(0, \cdot)$ attains the supremum for $G_\mu^{\mathrm{cont}}(0, 0)$ and hence solves the weak equation for $\mu$; subtracting the weak equations for $\mu$ and $\mu_*$ gives $\int_{[0, 1]} G_{\mu_*}^{\mathrm{cont}}(0, y) v(y)\,d(\mu - \mu_*)(y) = 0$ for all $v \in H^1(0, 1)$. Since $G_{\mu_*}^{\mathrm{cont}}(0, \cdot) > 0$ is continuous on $[0, 1]$, we obtain $\mu = \mu_*$. Part 1 follows, and the right singleton is symmetric.

In part 2, $X$ is nonincreasing and $Y$ is nondecreasing, so $Y(k) - X(k)$ increases strictly on $(0, \max(\gamma_0, \gamma_1)]$ from $-\infty$ as $k \to 0^+$ to $1$ and remains equal to $1$ for $k \ge \max(\gamma_0, \gamma_1)$; hence there is a unique $k_0 > 0$ where $X(k_0) = Y(k_0)$. Substituting $X(k_0) = Y(k_0)$ into (13) gives $H(k_0) = 0$ if $X(k_0) \in (0, 1)$ (as $A(X) = k_0 = B(X)$), $H(k_0) = B(0) - \gamma_0$ if $X(k_0) = Y(k_0) = 0$ (as $B(0) = k_0$), and $H(k_0) = A(1) - \gamma_1$ if $X(k_0) = Y(k_0) = 1$ (as $A(1) = k_0$). Because $m + \gamma_0 > B(0)$ and $m + \gamma_1 > A(1)$, we have $H(k_0) < m$. On $(k_0, \infty)$, $X(k) < Y(k)$; on the differentiable pieces, $X'(k) = -k^{-2}$ when $X(k) > 0$ (where $A(X(k)) = k$, so $A'(X(k)) = -k^2$) while $X'(k) = 0$ when $X(k) = 0$, and symmetrically for $Y(k)$. Both one-sided derivatives match across the switches $k = \gamma_0, \gamma_1$, so $H$ is $C^1$ with Lipschitz derivative $H'(k) = 2 + 2 k (Y(k) - X(k)) \ge 2$ on $[k_0, \infty)$, and $H(k) \to \infty$ as $k \to \infty$, yielding a unique root $k_* > k_0$ of $H(k_*) = m$ with $X_* < Y_*$.

For $\mu_*$ in (14), $k_* \ge A(X_*)$ and $k_* \ge B(Y_*)$ ensure $\mu_* \ge 0$ with $\mu_*([0, 1]) = H(k_*) = m$. Eliminating the affine exterior segments $[0, X_*]$ and $[Y_*, 1]$ leaves effective Robin coefficients $A(X_*)$ and $B(Y_*)$, which the endpoint atoms raise to $k_*$ on $[X_*, Y_*]$. Integrating the reduced energy against a test function $v \in H^1(X_*, Y_*)$ shows that $G := G_{\mu_*}^{\mathrm{cont}}(\cdot, y)$ satisfies $-G_{xx} + k_*^2 G = \delta_y$ on $(X_*, Y_*)$ together with the boundary-source equations
$$-G_x(X_*+, y) + k_* G(X_*, y) = \mathbf 1_{\{y = X_*\}}, \qquad G_x(Y_*-, y) + k_* G(Y_*, y) = \mathbf 1_{\{y = Y_*\}},$$
both of which are satisfied identically for all $x, y \in [X_*, Y_*]$ by the explicit symmetric positive kernel $G_{\mu_*}^{\mathrm{cont}}(x, y) = \frac{1}{2 k_*} e^{-k_* |x - y|}$. For $z < X_*$ (when $X_* > 0$, so $X_* + 1/\gamma_0 = 1/k_*$), conditioning at $X_*$ gives
$$G_{\mu_*}^{\mathrm{cont}}(z, z) = \frac{(z + 1/\gamma_0)(X_* - z)}{X_* + 1/\gamma_0} + \frac{1}{2 k_*}\left(\frac{z + 1/\gamma_0}{X_* + 1/\gamma_0}\right)^2 = \frac{1}{2 k_*} - \frac{k_*}{2}(X_* - z)^2 < \frac{1}{2 k_*},$$
and symmetrically for $z > Y_*$. Now let $\nu$ be the probability measure obtained by normalizing $\tilde\nu := \delta_{X_*} + \delta_{Y_*} + 2 k_* \mathbf 1_{[X_*, Y_*]}\,dx$ by $Z_c := 2 + 2 k_* (Y_* - X_*)$. For any $y \in [X_*, Y_*]$,
$$\int_{[0, 1]} e^{-2 k_* |x - y|}\,d\tilde\nu(x) = e^{-2 k_* (y - X_*)} + \int_{X_*}^y 2 k_* e^{-2 k_* (y - x)}\,dx + \int_y^{Y_*} 2 k_* e^{-2 k_* (x - y)}\,dx + e^{-2 k_* (Y_* - y)} = 2,$$
so $F(y) := \int G_{\mu_*}^{\mathrm{cont}}(x, y)^2\,d\nu(x) = 1/(2 k_*^2 Z_c)$ is constant on $[X_*, Y_*]$, while outside $[X_*, Y_*]$ (e.g. $z < X_*$) $G_{\mu_*}^{\mathrm{cont}}(x, z) = \frac{z + 1/\gamma_0}{X_* + 1/\gamma_0} G_{\mu_*}^{\mathrm{cont}}(x, X_*)$ yields $F(z) < F(X_*)$. Integrating (15) against $\nu$ proves $S_{\mathrm{cont}}(\mu) \ge S_{\mathrm{cont}}^*$, and equality forces $G_{\mu}^{\mathrm{cont}}(x, \cdot) = G_{\mu_*}^{\mathrm{cont}}(x, \cdot)$ for $\nu$-a.e. $x$, hence $\mu = \mu_*$ because $H^1(0, 1)$ is dense in $C([0, 1])$ and every explicit candidate column $G_{\mu_*}^{\mathrm{cont}}(x, \cdot)$ is strictly positive on $[0, 1]$. $\square$

```{=latex}
\begin{proposition}[Quadratic convergence to the continuum Robin minimax]\label{prop:continuum}
```

Fix $\gamma_0, \gamma_1, m > 0$. Under the mesh scaling $h = 1/(N - 1)$, $\alpha = \gamma_0 h$, $\beta = \gamma_1 h$, and $M = m h$, the rescaled discrete minimax value satisfies $|h S_N^*(M; \alpha, \beta) - S_{\mathrm{cont}}^*| = O(N^{-2})$ as $N \to \infty$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.continuum
label: PROVED
-->

*Proof of Proposition \ref{prop:continuum}.* At grid nodes $x_i = (i - 1) h$, (3) gives $a_i = h A(x_i)$ and $b_i = h B(x_i)$ identically. If $m + \gamma_0 \le B(0)$, then since $B(0) < B(h)$ for every $N \ge 2$, the discrete left singleton condition $m + \gamma_0 \le B(h)$ holds for every $N \ge 2$; hence the optimal discrete core is $[1, 1]$ and $h S_N^* = 1/(m + \gamma_0 + B(0)) = S_{\mathrm{cont}}^*$ identically (and symmetrically when $m + \gamma_1 \le A(1)$).

Assume now that $m + \gamma_0 > B(0)$ and $m + \gamma_1 > A(1)$. Because $B(h) \to B(0)$ and $A(1 - h) \to A(1)$ as $h \to 0$, for all sufficiently small $h$ we have $m + \gamma_0 > B(h)$ and $m + \gamma_1 > A(1 - h)$, excluding both boundary singletons. An interior discrete singleton at $x_i \in (0, 1)$ would require $m + A(x_i) \le B(x_i + h)$ and $m + B(x_i) \le A(x_i - h)$, whence $2 m \le (A(x_i - h) - A(x_i)) + (B(x_i + h) - B(x_i)) = O(h)$, which is impossible for small $h$ since $m > 0$. Therefore, for all sufficiently small $h$, the actual optimal discrete core $[l, r]$ given by Theorem \ref{thm:infimum} is multi-site ($n \ge 2$).

Set $k := t / h$, $x := x_l = (l - 1) h$, and $y := x_r = (r - 1) h$, so $n - 2 = (y - x - h)/h$. The discrete mass equation (6) divided by $h$ reads
$$2 k + (y - x - h) \frac{k^2}{1 + k h} = m + A(x) + B(y). \tag{16}$$
Since $A(x) \le \gamma_0$, $B(y) \le \gamma_1$, and $y - x \le 1$, (16) yields uniform bounds $k \le (m + \gamma_0 + \gamma_1)/2$ and $2 k + k^2 \ge m$, so $k$ stays bounded away from $0$ and $\infty$ independently of $h$. Moreover, the exact feasibility inequalities $t \ge \max(a_l, b_r)$, $t \le a_{l-1}$ (if $l > 1$), and $t \le b_{r+1}$ (if $r < N$) divide by $h$ to give $k \ge A(x)$, $k \le A(x - h)$ if $x > 0$, $k \ge B(y)$, and $k \le B(y + h)$ if $y < 1$. Because $X(k) = \max(0, 1/k - 1/\gamma_0)$ and $Y(k) = \min(1, 1 + 1/\gamma_1 - 1/k)$, these inequalities force
$$0 \le x - X(k) \le h, \qquad 0 \le Y(k) - y \le h,$$
and in particular $X(k) \le x < y \le Y(k)$. Define $R(k; u, v) := 2 k + (v - u) k^2 - A(u) - B(v)$, so $R(k; X(k), Y(k)) = H(k)$. Note $\partial_u R(k; u, v) = -k^2 + A(u)^2$ and $\partial_v R(k; u, v) = k^2 - B(v)^2$. When $X(k) > 0$, $A(X(k)) = k$ gives $\partial_u R(k; X(k), Y(k)) = 0$; when $X(k) = 0$ and $x > 0$, the bounds $k \ge \gamma_0 = A(0)$ and $k \le A(x - h) \le \gamma_0$ force $k = \gamma_0$ and $x = h$, so again $\partial_u R(k; 0, Y(k)) = 0$; and when $X(k) = x = 0$, $x - X(k) = 0$. Hence $\partial_u R(k; X(k), Y(k))(x - X(k)) = 0$ in all cases, and symmetrically $\partial_v R(k; X(k), Y(k))(y - Y(k)) = 0$ always (as $Y(k) < 1$ forces $\partial_v R = 0$, $Y(k) = 1$ with $y < 1$ forces $k = \gamma_1$ and $\partial_v R = 0$, and $Y(k) = y = 1$ gives $y - Y(k) = 0$). By Taylor's theorem on $R(k; \cdot, \cdot)$ around $(X(k), Y(k))$, using boundedness of $A'', B'', k$ and $|x - X(k)|, |y - Y(k)| \le h$, we obtain $R(k; x, y) = H(k) + O(h^2)$. Rewriting (16) as $R(k; x, y) - \frac{h k^2 (1 + k(y - x))}{1 + k h} = m$ therefore gives
$$H(k) - m = \frac{h k^2 (1 + k(y - x))}{1 + k h} + O(h^2) = h k^2 (1 + k(Y(k) - X(k))) + O(h^2).$$
Since $H(k_*) = m$ and $H' \ge 2$ on $[k_0, \infty)$, we first get $|k - k_*| \le \frac{1}{2}|H(k) - m| = O(h)$. Since $H'$ is Lipschitz with $H'(k_*) = 2 (1 + k_* (Y_* - X_*))$, expanding $H(k) - H(k_*) = H'(k_*)(k - k_*) + O((k - k_*)^2)$ cancels the factor $1 + k_*(Y_* - X_*)$ and gives $k - k_* = \frac{1}{2} k_*^2 h + O(h^2)$. Substituting this into the optimal rescaled discrete diagonal yields
$$h S_N^* = \frac{1}{2 k} \cdot \frac{1 + k h}{1 + \frac{1}{2} k h} = \frac{1}{2 k}\Big(1 + \frac{1}{2} k h + O(h^2)\Big) = \frac{1}{2 k_*} + O(h^2) = S_{\mathrm{cont}}^* + O(N^{-2}). \quad \square$$

*Proof of Theorem \ref{thm:infimum}.* Combining Lemmas \ref{lem:schur_wings}, \ref{lem:core_inverse}, and \ref{lem:dual_weights} with Proposition \ref{prop:partition} establishes the uniqueness of $w_*$, the active-core formulas (6)-(8), the singleton regime, and the disjoint-interior cover, while Lemma \ref{lem:continuum_opt} and Proposition \ref{prop:continuum} establish the $O(N^{-2})$ continuum convergence rate. $\square$

Figure \ref{fig:convergence} confirms this $O(N^{-2})$ convergence across both full-core and partial-interior-core continuum Robin regimes up to $N = 640$.

![Log-log error $|h S_N^* - S_{\mathrm{cont}}^*|$ versus path size $N$ ($h = 1/(N-1)$) for a full-core regime ($\gamma_0 = \gamma_1 = 2$, $M_{\mathrm{cont}} = 10$, blue circles) and a partial interior-core regime ($\gamma_0 = \gamma_1 = 5$, $M_{\mathrm{cont}} = 2$, green squares), tracking the reference $N^{-2}$ slope (dashed line).\label{fig:convergence}](figures/fig2_continuum_convergence.png){width=78%}

<!-- audio-description
Figure 2 is a log-log plot of the absolute error |h S_N^* - S_cont^*| on the vertical axis against path size N = 20, 40, 80, 160, 320, 640 on the horizontal axis. Two curves, blue circles for the full core (gamma_0 = gamma_1 = 2, M_cont = 10) and green squares for the partial interior core (gamma_0 = gamma_1 = 5, M_cont = 2), descend linearly from roughly 3e-4 at N = 20 to roughly 4e-7 at N = 640, parallel to the dashed reference line of slope -2.
-->

Both regimes maintain constant slope $-2$ cleanly from $N = 20$ through $N = 640$, matching Proposition \ref{prop:continuum} without sublinear degradation even when the optimal support boundaries move across grid points.

# Exact minimax on the finite cycle {#sec.cycle}

*Proof of Theorem \ref{thm:cycle}.* Index the vertices of $C_N$ ($N \ge 3$) by $0, 1, \dots, N - 1$ modulo $N$. For every $w \in \Delta_N(M)$ ($M > 0$), $L_{C_N} + \mathrm{diag}(w)$ is an irreducible Stieltjes matrix, so by the same second-derivative calculation as Lemma \ref{lem:strict_convex}, $S_{C_N}$ is strictly convex on $\Delta_N(M)$.

For part 1, let $\sigma$ denote the cyclic shift $(\sigma w)_j := w_{j-1 \bmod N}$. By cyclic invariance of $L_{C_N}$, $S_{C_N}(\sigma^m w) = S_{C_N}(w)$ for all $m$. Averaging over $m = 0, \dots, N - 1$ yields the uniform weight vector $\bar w = (M/N)\mathbf 1$, and strict convexity gives $S_{C_N}(\bar w) \le \frac{1}{N} \sum_{m=0}^{N-1} S_{C_N}(\sigma^m w) = S_{C_N}(w)$ with equality if and only if $w = \bar w$. Setting $m := M/N = 2(\cosh h - 1) = r + r^{-1} - 2$ with $r = e^{-h} = (1 + t)^{-1} \in (0, 1)$, define
$$G_{0, k} := \frac{r (r^k + r^{N - k})}{(1 - r^2)(1 - r^N)} = \frac{\cosh\big(h(\frac{N}{2} - k)\big)}{2 \sinh h \sinh(N h / 2)} \qquad (0 \le k \le N - 1).$$
Checking $(2 + m) G_{0, k} - G_{0, k - 1 \bmod N} - G_{0, k + 1 \bmod N}$ directly via $(r + r^{-1})(r^k + r^{N-k}) = r^{k+1} + r^{k-1} + r^{N-k+1} + r^{N-k-1}$ gives $1$ at $k = 0$ (where $(1 + r^2)(1 + r^N) - 2 r(r + r^{N-1}) = (1 - r^2)(1 - r^N)$) and $0$ for $1 \le k \le N - 1$. By cyclic symmetry, every diagonal entry of $(L_{C_N} + (M/N) I)^{-1}$ equals $G_{0, 0}$, proving (9).

For part 2, strict convexity implies that any maximizer of $S_{C_N}$ on $\Delta_N(M)$ is an extreme point $M e_i$. By cyclic symmetry, all $N$ spikes share the value $S_{C_N}(M e_0)$. Fix $j \in \{0, \dots, N - 1\}$ and define
$$u_k := \frac{1}{M} + \frac{\min(j, k)\big(N - \max(j, k)\big)}{N} \qquad (0 \le k \le N - 1).$$
We verify $(L_{C_N} + M e_0 e_0^T) u = e_j$. At $k = 0$, $u_0 = 1/M$, $u_1 = 1/M + (N - j)/N$ (for $j \ge 1$) and $u_{N-1} = 1/M + j/N$, so $(2 + M) u_0 - u_1 - u_{N-1} = 1$ if $j = 0$ (since $u_1 = u_{N-1} = 1/M$) and $1 - (N - j)/N - j/N = 0$ if $j \ge 1$. For $0 < k < j$, $u_k$ is affine in $k$, so $(L_{C_N} u)_k = 0$; similarly for $j < k < N$ (with $u_N := u_0 = 1/M$). At $k = j \ge 1$, $(u_j - u_{j-1}) + (u_j - u_{j+1}) = (N - j)/N + j/N = 1$. Hence $(L_{C_N} + M e_0 e_0^T)^{-1}_{jj} = u_j = \frac{1}{M} + \frac{j(N - j)}{N}$. Since $4 j(N - j) = N^2 - (N - 2j)^2 \le N^2$, integer floor arithmetic yields $j(N - j) \le \lfloor N^2 / 4 \rfloor$, with equality attained at $j = \lfloor N/2 \rfloor$ and $j = \lceil N/2 \rceil$. Taking $\max_{0 \le j \le N - 1} u_j$ gives (10), with exclusive attainment at the $N$ single-site grounds $M e_i$. $\square$

Figure \ref{fig:envelope} compares the minimax envelope on $P_8$ ($\alpha = 0.3$, $\beta = 1.2$) against uniform allocation and shows the exact gap between the uniform infimum and spike supremum on cycles $C_N$ ($N = 3, \dots, 20$).

![Minimax envelope on $P_8$ ($\alpha = 0.3$, $\beta = 1.2$) across budgets $M$ (left), comparing the active-core infimum $S_*$, uniform budget $w_j = M/N$, and boundary-spike supremum $S_{\max}$, alongside exact cycle minimax bounds on $C_N$ ($M = 2.0$, $N = 3, \dots, 20$) (right).\label{fig:envelope}](figures/fig3_minimax_envelope_and_cycles.png){width=96%}

<!-- audio-description
Figure 3 shows two side-by-side panels. The left panel uses log-log axes on P_8 (alpha = 0.3, beta = 1.2) for budget M from 0.02 to 10: the red boundary-spike supremum decreases slowly from 2.78 to 2.60, the dashed gray uniform curve falls below it from 2.72 to 0.45, and the blue active-core infimum lies strictly lowest from 2.64 to 0.39, with light blue shading between infimum and supremum. The right panel plots worst-case diagonal against cycle length N = 3 to 20 at M = 2.0: the red spike supremum grows nearly linearly from 1.17 at N = 3 to 5.50 at N = 20, while the blue uniform infimum rises slowly from 0.68 to 1.57.
-->

On $P_8$, the uniform allocation lies noticeably above the active-core optimum because spreading weight evenly across boundary vertices does not offset boundary asymmetry, while on $C_N$ the spike supremum scales linearly with $N$ as the uniform infimum saturates toward $1/(2 \sinh h)$.

# Formal verification and numerical checks {#sec.checks}

## Lean 4 formalization {#sec.lean}

The directory `lean/` contains a standalone Lean 4 project on Mathlib v4.36.0 (`DiscreteGreenMinimax.lean` together with `Defs.lean`, `PathCore.lean`, `CycleAndWings.lean`, and `AxiomsCheck.lean`), accompanied by the compact statement-audit file `lean/Challenge.lean` (which holds the 12 theorem signatures as literal `sorry` templates checked against the compiled library via `lean-challenge-check`). The proof library builds with zero `sorry` placeholders, passes `leanchecker` on all submodules, and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` across all 12 audited declarations:

1. `tridiagonal_core_inverse`: exact entrywise identity $(L_{[l, r]}(a, b) + \mathrm{diag}(w)) G_{\mathrm{core}} = I_n$ for all $n \ge 2$ and $t > 0$.
2. `dual_geometric_convolution` and `dual_variational_optimality`: exact geometric-weight convolution sum $1 + q$ and the conditional weighted variational lower bound (assuming the convexity tangent, probability normalization, support equality, dual bound, and budget hypotheses realized in Lemma \ref{lem:dual_weights}).
3. `wing_cond_recurrence`, `wing_cond_strict_anti`, `outer_diag_bound`, `singleton_threshold_equiv`, and `core_append_transition`: scalar wing-conductance recurrence and strict monotonicity, single-step downward diagonal bound, singleton threshold equivalence, and mass/weight append identities at $t = a_{\mathrm{new}}$.
4. `schur_loss_strict_mono`: strict monotonicity of the scalar factor $X^2/(1/M + X(D-X)/D)$ behind Theorem \ref{thm:supremum}.
5. `cycle_spike_inverse`, `cycle_spike_max`, and `cycle_uniform_inverse`: exact single-site spike inverse across all modular rows and columns, the $\lfloor N^2/4 \rfloor / N$ upper bound, and the periodized origin-column Green's recurrence on $C_N$ ($N \ge 3$).

All twelve statements in `lean/Challenge.lean` are phrased algebraically in terms of $1 + t$ and $r = (1 + t)^{-1}$ so that no transcendental functions are required; the analytic matrix-positivity, strict convexity, free-kernel inversion, continuous branch assembly, and continuum convergence proofs remain in prose.

## C99 interval certification and Python checks {#sec.numerics}

The zero-libm C99 certifier `code/certify_discrete_green.c` performs an exact `int64_t` / `__int128` rational sweep over all $N(N+1)/2$ active cores, executes outward-rounded IEEE-754 MXCSR interval Riccati continuant checks (enforcing enclosure width at most $10^{-11}$ on path $S_*$, weight sum, diagonal, off-diagonal inverse residual, dual weight $F_k$, and cycle Green row enclosures, verifying strict outward separation $G_{jj}^{\mathrm{hi}} < S_*^{\mathrm{lo}}$ on every non-tie outer vertex with only genuinely tied immediate neighbors exempted, and verifying strict dual separation $F_k^{\mathrm{hi}} < F_{\mathrm{core}}^{\mathrm{lo}}$ on all outer vertices while checking budget, plateau diagonal, and tied $S_*$ compatibility by interval overlap against the exact feasibility and algebraic solution data), checks exact rational cycle spike inverses and simultaneous four-core ties ($N = 5$, $M = 1/6$), and passes a five-mutant paired sabotage selftest (rejecting wrong cores, perturbed weights, and deliberately widened enclosures). High-precision 50-digit `mpmath` and NumPy checks in `code/verify.py` and `code/verify_boundary_scan.py` test all regimes, 500 random $(\alpha, \beta, M)$ partition triples plus explicit deterministic boundary ties (`P_5` four-way tie and reflected `P_2` endpoint transitions, verifying identical $(w_*, S_*)$), 500 random simplex adversaries per path regime, cycles $C_3$ through $C_{20}$, and continuum convergence up to $N = 640$. Table \ref{tab:checks} summarizes the verified benchmarks.

| Regime | $(\alpha, \beta, M)$ or $(N, M)$ | $S_*$ | Residual |
|:---|:---|---:|---:|
| Path singleton ($P_2$) | $(0.2, 2.0, 0.5)$ | $0.7317073171$ | $1.1 \times 10^{-51}$ |
| Interior singleton ($P_5$) | $(1.0, 1.0, 0.125)$ | $1.2631578947$ | $4.2 \times 10^{-52}$ |
| Asymmetric core ($P_8$) | $(0.3, 1.2, 0.05)$ | $2.4752449076$ | $1.2 \times 10^{-50}$ |
| Asymmetric core ($P_8$) | $(0.3, 1.2, 3.0)$ | $0.7385400213$ | $1.6 \times 10^{-51}$ |
| Symmetric core ($P_{10}$) | $(2.0, 2.0, 4.0)$ | $0.6396233959$ | $1.5 \times 10^{-51}$ |
| Full core ($P_{12}$) | $(0.5, 0.5, 2.0)$ | $1.1167201444$ | $2.4 \times 10^{-51}$ |
| Large path ($P_{15}$) | $(0.1, 3.0, 0.8)$ | $1.9824105270$ | $6.2 \times 10^{-51}$ |
| Cycle minimax ($C_7$) | $(7, 1.24)$ | $1.2943818468$ | $8.9 \times 10^{-16}$ |
| Cycle minimax ($C_{15}$) | $(15, 0.50)$ | $3.1058759956$ | $1.1 \times 10^{-14}$ |

: Verified 50-digit `mpmath` (paths) and float64 (cycles) matrix-inverse checks matching Theorems \ref{thm:infimum} and \ref{thm:cycle}.\label{tab:checks}

All table benchmarks and randomized simplex adversaries satisfy the closed-form optimality bounds within working precision across both singleton and multi-site regimes.

# Concluding remarks {#sec.concluding}

We have established complete closed-form solutions for both extrema of the worst-case pointwise Green's diagonal $S_N(w; \alpha, \beta) = \max_j (L + \mathrm{diag}(w))^{-1}_{jj}$ on finite Robin paths $P_N$ ($N \ge 2$) and ungrounded cycles $C_N$ ($N \ge 3$) under a nonnegative vertex budget $\sum_j w_j = M > 0$. On the path, strict convexity and Schur-loss monotonicity force the supremum onto one of the two boundary vertex spikes $M e_1$ or $M e_N$, while the unique infimum is governed by a contiguous active plateau core $[l, r]$ that includes a genuine interior singleton phase absent for positive budgets in the continuum interior. On the cycle, cyclic symmetry gives the unique uniform minimizer and exact single-site spike supremum $1/M + \lfloor N^2/4 \rfloor / N$.

## Scope {#sec.scope}

The results cover finite unweighted paths $P_N$ ($N \ge 2$) with positive Robin weights $\alpha, \beta > 0$ and ungrounded cycles $C_N$ ($N \ge 3$) under nonnegative vertex potentials $w \ge 0$ summing to $M > 0$. General graphs with cycles or higher-degree vertices, edge-conductance optimization, and sign-indefinite or negative vertex potentials lie outside the scope of this work.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/`, the zero-libm C99 certifier and Python verification scripts in `code/`, archived logs and checksums in `results/`, figures in `figures/`, and an introduction for non-specialists in `intro/`. The C99 certifier `code/certify_discrete_green.c` compiles cleanly with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin`, emits zero FMA instructions under `objdump -d`, produces byte-identical SHA-256 outputs across `-O0`, `-O2`, and `-fsanitize=undefined,address` on GCC 15.2 (and across `-O0` and `-O2` on GCC 13.3), and passes its paired `--selftest` sabotage harness. Run `make check`, `make c99`, `make figures`, and `make lean` (together with `lake env leanchecker` and `lean-challenge-check`, plus optional GCC 13 cross-verification documented in `README.md`) to reproduce all checks and builds. The code and data are archived at https://github.com/mik-tf/discrete-path-cycle-green-diagonal-minimax (DOI: 10.5281/zenodo.25837450).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to A. Ghosh, S. Boyd, and A. Saberi, whose convex optimization analysis of total effective resistance on graphs in *Minimizing Effective Resistance of a Graph* [GBS08] is the starting point of the pointwise minimax problem studied here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[BCE00]** E. Bendito, A. Carmona, A. M. Encinas, *Solving boundary value problems on networks using equilibrium measures*, J. Funct. Anal. **171** (2000), no. 1, 155-176, doi:10.1006/jfan.1999.3528.
- **[BDX04]** S. Boyd, P. Diaconis, L. Xiao, *Fastest mixing Markov chain on a graph*, SIAM Rev. **46** (2004), no. 4, 667-689, doi:10.1137/S0036144503423264.
- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[ESVK11]** W. Ellens, F. M. Spieksma, P. Van Mieghem, A. Jamakovic, R. E. Kooij, *Effective graph resistance*, Linear Algebra Appl. **435** (2011), no. 10, 2491-2506, doi:10.1016/j.laa.2011.02.024.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
- **[KR93]** D. J. Klein, M. Randić, *Resistance distance*, J. Math. Chem. **12** (1993), no. 1, 81-95, doi:10.1007/BF01164627.
- **[NP25]** A. Nachmias, Y. Peres, *Potentials in recurrent networks: a survey*, arXiv:2507.05793 (2025).
