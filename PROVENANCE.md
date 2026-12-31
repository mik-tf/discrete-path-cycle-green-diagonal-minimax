# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | cd3b7b954 | Initial manuscript, Lean 4 formalization, zero-libm C99 certifier, 50-digit Python checks, and figures |
| 2026-12-30 | 3fadbbdfc | Round 1 referee repairs: self-contained continuum optimizer Lemma 6, two-sided O(N^-2) rate proof, strict C99 bounds, partition tie sweeps |
| 2026-12-30 | 45ab87560 | Round 2 referee repairs: Lemma 6 endpoint boundary-source equations, Proposition 2 vanishing-displacement derivatives, strict C99 non-tie guards, accepted R3 |
| 2026-12-30 | 4833e255e | Part A hygiene repairs: Figure 1 headroom, proof anchors, deterministic float64 verify output, PDF rebuild on mdtexpdf d5e7fba, accepted R4 |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Qwen (Alibaba)`), checked by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Classification | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Variational identity (2) and M-matrix discrete maximum principle | cited (standard tool applied) | Finite-dimensional Cauchy-Schwarz and Stieltjes maximum principle outside algebraic Lean core | ChatGPT (OpenAI) |
| Lemma 1 (strict convexity of $w \mapsto G(w)_{jj}$ and extreme-point attainment) | cited (standard tool applied) | Second-order resolvent Frechet derivative and strict convexity on compact simplex outside algebraic Lean core | ChatGPT (OpenAI) |
| Lemma 2 (free Green's formula (11)) and Sherman-Morrison update | new formula with cited rank-1 tool | Explicit $N \times N$ free tridiagonal inverse and rank-1 update outside algebraic Lean core | ChatGPT (OpenAI) |
| Theorem 1 (endpoint comparison, concave quadratic argmax, and interior vs boundary conditions) | new | Global comparison across extreme points using Lean `schur_loss_strict_mono` + reflection | ChatGPT (OpenAI) |
| Lemma 3 (Schur block reduction, affine wing extension (12), and downward iteration) | new | Inductive Schur elimination and wing recurrence assembly (scalar step verified in Lean `outer_diag_bound`) | ChatGPT (OpenAI) |
| Theorem 2 mass quadratic root and feasibility equivalences | new | Root sign, $p(d) = d^2/(1+d)$ monotonicity, and sentinel conventions linking Theorem 2 to Lemma 4 | ChatGPT (OpenAI) |
| Lemma 5 (off-core dual wing decay, normalization, convexity tangent instantiation, and uniqueness) | new assembly with cited KKT tool | Off-core affine scaling, tangent inequality instantiation, and strict convexity uniqueness (core sum and weighted bound verified in Lean) | ChatGPT (OpenAI) |
| Proposition 1 (initial singleton/tie cases, simultaneous tie growth, continuous branch coverage, disjoint interiors) | new | Continuity of quadratic root $t(M)$ and simultaneous-tie growth across breakpoints (append algebra verified in Lean `core_append_transition`) | ChatGPT (OpenAI) |
| Lemma 6 (continuum $H^1(0,1)$ Robin minimax, endpoint boundary-source equations, exterior conditioning, and uniqueness) | new continuum theorem with cited Riesz/density tools | Infinite-dimensional Sobolev bilinear form, Riesz representation, and measure uniqueness outside finite Lean core | ChatGPT (OpenAI) |
| Proposition 2 (actual-core exclusion of singletons and two-sided $O(N^{-2})$ Taylor/Lipschitz estimate) | new | Asymptotic Taylor and Lipschitz analysis of $H(k)$ on actual discrete multi-site cores | ChatGPT (OpenAI) |
| Theorem 3 (cyclic averaging uniqueness, midpoint floor attainment, and hyperbolic conversion on $C_N$) | new | Finite cyclic averaging, hyperbolic identity, and periodized Green assembly (`cycle_spike_inverse`, `cycle_spike_max`, `cycle_uniform_inverse` in Lean) | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited: [GBS08] (doi:10.1137/050645452, Sections 2.4, 2.5, and 8), [BDX04] (doi:10.1137/S0036144503423264), [ESVK11] (doi:10.1016/j.laa.2011.02.024), [CY00] (doi:10.1006/jcta.2000.3094), [BCE00] (doi:10.1006/jfan.1999.3528), [KR93] (doi:10.1007/BF01164627), [NP25] (arXiv:2507.05793).
- Scope note: Checked accessible proof bodies and intermediate estimates in the cited works ([GBS08] Sections 2.4, 2.5, and 8 cover grounded diagonals and monotone convex resistance SDPs without closed-form active-core solutions; [KR93] covers parallel-arc resistance distance on $C_N$ without minimax optimization; [CY00] covers fixed-potential Green's kernels without minimax vertex-grounding partitions; [BCE00] covers equilibrium measures for fixed boundary value problems; [BDX04], [ESVK11], and [NP25] concern Markov mixing, Kirchhoff indices, and infinite recurrent networks). Full text of all cited papers is not asserted where abstract/section checks sufficed, and general continuum minimax priority beyond the searched sources is scoped to those consulted works.
- Search coverage note: The 2026-12-30 search queried arXiv, OpenAlex, Crossref, GitHub, and Hexagon cleanly for 2020 to 2026 (`Zenodo` returned `IncompleteRead` errors on two of three queries, leaving `Zenodo` partial across manually screened returned records; MathSciNet and Google Scholar were not queried).
- Verdict: Scoped CLEAR within the searched 2020-2026 records and consulted adjacent works.
