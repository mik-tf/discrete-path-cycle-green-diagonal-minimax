---
title: "Where to stake a chain: exact balancing for the worst-case Green's diagonal on paths and cycles"
description: "A plain-language introduction to the exact closed-form minimax and supremum solutions for the worst-case discrete Green's diagonal on finite paths and cycles."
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
header_title: "Where to stake a chain"
---

**Abstract.** Imagine a chain of $N$ electrical nodes connected by unit wires, tied to the ground at both ends through springs of strength $\alpha$ and $\beta$. If you are given a fixed budget $M$ of extra grounding springs to attach to the nodes, where should you place them to keep the worst-case voltage drop across every node as small as possible, and where would an adversary place them to make it as large as possible? On a discrete chain, unlike a continuous wire, a small budget can lock onto a single interior node before spreading outward into a flat plateau with sharp endpoint spikes. It accompanies a research paper that contains the proofs.

**Keywords.** discrete Green's function; effective resistance; minimax optimization; finite paths and cycles; Robin Laplacian.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837450](https://doi.org/10.5281/zenodo.25837450). This text is licensed under CC BY 4.0.*

# The voltage at the weakest link {#sec.weakest}

Take a row of $N$ nodes $1, 2, \dots, N$. Each neighbor pair is joined by a unit resistor, while node $1$ is wired to the ground with conductance $\alpha > 0$ and node $N$ with conductance $\beta > 0$. If we inject a unit current at node $j$ and measure the resulting voltage at node $j$, we get the diagonal entry $G_{jj}$ of the inverse matrix $(L + \mathrm{diag}(w))^{-1}$, where $w_j \ge 0$ is the extra grounding conductance we install at node $j$.

Our goal is to understand the two extremes of the worst-case diagonal $S_N(w) = \max_j G_{jj}$ when the total budget $\sum_{j=1}^N w_j = M > 0$ is fixed.

# How an adversary makes the chain sag {#sec.adversary}

Suppose you want to *maximize* the worst-case voltage drop $S_N(w)$ while still spending the full budget $M$. Spreading the budget helps keep every node grounded, so an adversary instead concentrates all of $M$ at a single node. Putting the entire budget on an interior node pulls down its neighbors on both sides; putting it at an endpoint leaves the rest of the chain as exposed as possible.

The research paper proves that the worst-case maximum is always achieved by piling the whole budget $M$ onto one of the two boundary endpoints ($M e_1$ or $M e_N$). Even then, the weakest node under a boundary spike need not sit at the opposite end: if both boundary springs $\alpha$ and $\beta$ are strong, the highest voltage drop occurs near the middle of the path.

# The plateau core and the discrete singleton {#sec.plateau}

Minimizing $S_N(w)$ does the opposite: it levels the peaks of $G_{jj}$. When the free path has a unique weakest node $i_0$ and the budget $M$ is small, every bit of budget goes straight onto $i_0$ alone, keeping all other nodes at zero weight. This *singleton* regime exists because the vertices sit a unit step apart; on a continuous wire, an interior point mass immediately splits into an interval for any positive budget.

Once $M$ crosses an exact threshold (rational when $\alpha$ and $\beta$ are rational), neighboring nodes catch up to the peak voltage and join a contiguous active core $[l, r]$. Inside this core, every diagonal entry $G_{jj}$ sits at the exact same height $S_*$, every interior weight $w_{*, j}$ ($l < j < r$) takes a constant value $2(\cosh h - 1)$, and the two boundary core sites $l$ and $r$ absorb the remaining budget needed to balance the unloaded wings. Figure \ref{fig:intro_profiles} illustrates this transition on an asymmetric eight-node path.

![Optimal grounding weights (left) and resulting node voltages (right) on an asymmetric eight-node path at three budgets. As the budget grows, the active core widens and keeps the diagonal completely flat across all active vertices.\label{fig:intro_profiles}](../figures/fig1_active_core_profiles.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side panels for an 8-node path. On the left, the optimal weights are zero outside the active core, constant across interior core nodes, and peaked at the active core endpoints. On the right, the diagonal Green entries form a horizontal plateau across the active core and drop strictly below the plateau on the unloaded wing nodes.
-->

When the number of nodes $N$ grows under the mesh scaling $h = 1/(N-1)$, $\alpha = \gamma_0 h$, $\beta = \gamma_1 h$, and $M = M_{\mathrm{cont}} h$, the rescaled discrete minimax constant $h S_N^*$ converges at the quadratic rate $O(N^{-2})$ to the continuum Robin minimax value.

# Closing the chain into a ring {#sec.ring}

If the two ends of the path are joined into a cycle $C_N$ of $N \ge 3$ nodes with no fixed boundary springs, rotational symmetry forces the unique best allocation to be uniform ($w_j = M/N$), giving a clean hyperbolic cotangent formula. Conversely, concentrating all budget $M$ at one node leaves the opposite side of the ring farthest from ground, producing the exact supremum $1/M + \lfloor N^2 / 4 \rfloor / N$.

# Acknowledgements {-}

We are grateful to A. Ghosh, S. Boyd, and A. Saberi, whose convex optimization analysis of total effective resistance on graphs in *Minimizing Effective Resistance of a Graph*, SIAM Review 50 (2008), led us to the pointwise minimax problem on which the paper is built.

# Use of AI {-}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {-}

The full statements, complete proofs, Lean 4 formalization, and zero-libm C99 certificates are in the research paper, archived at https://github.com/mik-tf/discrete-path-cycle-green-diagonal-minimax.

# References {-}

- **[BCE00]** E. Bendito, A. Carmona, A. M. Encinas, *Solving boundary value problems on networks using equilibrium measures*, J. Funct. Anal. **171** (2000), no. 1, 155-176, doi:10.1006/jfan.1999.3528.
- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
