# KGeodeticTuran: Effective Thresholds, Source-and-Sink-Free Extremal Theory, `n = kr + 1` Classification, and `n = 3k` Non-Uniqueness for `k`-Geodetic Digraphs

Unconditional pure-kernel Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`, targeted imports) resolving Conjecture 10 of James Tuite, Grahame Erskine, and Nika Salia (*Turán problems for k-geodetic digraphs*, [arXiv:2102.04957v2](https://arxiv.org/abs/2102.04957); *Graphs and Combinatorics* **39**:25, 2023, `doi:10.1007/s00373-023-02619-x`), together with a universal linear-error upper bound, the exact `n = kr + 1 ≥ 10⁵ k²³` extremal classification for `k ≥ 2`, and the `n = 3k` non-uniqueness family `H_k` (`k ≥ 3`) refuting the Section 2 Table 1 uniqueness remark.

Companion page: https://mathdiscoveries.org/results/arxiv-2102-04957-turan-problems-for-k-geodetic-synthesis

> **Status & AI Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` will take place in the Palomar submission pipeline after submission.

## Compared Theorems (`Challenge.lean` vs. `Solution.lean`)

All 6 compared theorems (`C1`–`C6`) are unconditional pure-kernel results with zero external hypotheses, zero `sorry` outside `Challenge.lean` stubs, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across all explicitly listed `#print axioms` queries in `KGeodeticTuran/Verify.lean`:

| Claim | Declaration | Role | Summary |
|---|---|---|---|
| **C1** | `KGeodeticTuran.linear_error_upper_bound` | supporting | For every `k ≥ 2` and every finite source- and sink-free `k`-geodetic digraph `G` of order `n ≥ 1`, `|E(G)| ≤ n² / k² + k⁴ n`. |
| **C2** | `KGeodeticTuran.extremal_size_exact` | core | For every `k ≥ 2` and `n ≥ N(k) = 10⁵ k²³`, `ex(n; k) = ex_{≥ 1}(n; k) = f(n, k) = ⌊n/k⌋² + (k - 2)⌊n/k⌋ + 2(n mod k)`, attained by a strongly connected `k`-geodetic digraph. |
| **C3** | `KGeodeticTuran.extremal_strongly_connected_and_div_unique` | core | For `k ≥ 2` and `n ≥ N(k)`, every source- and sink-free `k`-geodetic digraph of order `n` and size `f(n, k)` is strongly connected; if `k ∣ n`, it is unique up to directed isomorphism (`G(n, k)`). |
| **C4** | `KGeodeticTuran.classification_kr_plus_one_ge_three` | core | For `k ≥ 3` and `n = kr + 1 ≥ N(k)`, the extremal `k`-geodetic digraphs (equivalently source- and sink-free or strongly connected) form exactly `2r` pairwise non-isomorphic classes (`B_{k;r,t}`, `B'_{k;r,t}`, `C_{k;r}`, `D_{k;r}`), with `B_{k;r,0}`, `B_{k;r,r-1}`, `C_{k;r}`, `D_{k;r}` self-converse. |
| **C5** | `KGeodeticTuran.classification_kr_plus_one_eq_two` | core | For `k = 2` and `n = 2r + 1 ≥ N(2)`, the extremal `2`-geodetic digraphs (equivalently source- and sink-free or strongly connected) form exactly `2r + 1` pairwise non-isomorphic classes: the `2r` classes above plus the self-converse digraph `A_{2;r}`. |
| **C6** | `KGeodeticTuran.non_uniqueness_three_k` | core | For every `k ≥ 3`, `H_k` has order `3k`, size `3k + 3 = |E(G(3k, k))| = f(3k, k)`, is Hamiltonian, strongly connected, and `k`-geodetic, while its underlying undirected graph is not isomorphic to that of `G(3k, k)` (and hence `H_k ≇ G(3k, k)`). |

## Architecture

- `Challenge.lean`: Self-contained Palomar specification defining `Digraph`, `Digraph.Walk`, `Digraph.IsKGeodetic`, `Digraph.NoSourceNoSink`, `Digraph.StronglyConnected`, `Digraph.IsHamiltonian`, `Digraph.edgeCount`, `Digraph.Iso`, `Digraph.rev`, `Digraph.underlying`, `targetSize`, `thresholdN`, `G_kr`, `B_krt`, `C_kr`, `D_kr`, `A_2r`, `ExtremalIdx`, `extremalDigraph`, `extremalDigraph2`, `VertH`, `H_k`, and the 6 theorem stubs `C1`–`C6`.
- `Solution.lean`: Thin entry point re-exporting the proved library `KGeodeticTuran`.
- `KGeodeticTuran/Defs.lean`: Core definitions matching `Challenge.lean` identically.
- `KGeodeticTuran/Basic.lean`: Walk combinators, reversal, isomorphism invariance, semidegrees, and `1 + k d⁺(u) ≤ n`.
- `KGeodeticTuran/LowerBound.lean`: Lower-bound family `G(n, k)` (`lower_bound_attained`), `G_kr` size, and full proof of **C6** (`non_uniqueness_three_k`).
- `KGeodeticTuran/LinearBound.lean`: Distance-to-`V₀` `k`-coloring, heavy-arc counting, color-class variance bound from counting increasing pairs, and full proof of **C1** (`linear_error_upper_bound`).
- `KGeodeticTuran/CleanChains.lean`: Quantitative stability of color classes, extraction of `p ≥ R - D₀` clean chains, safe-arc charging, and construction of the `r`-sets `A, B` satisfying `(P1)`–`(P3)`.
- `KGeodeticTuran/Menger.lean`: Self-contained pure-kernel proof of the cut-to-paths direction of directed vertex Menger's theorem (adapting Göring's induction on `edgeCount` by deleting arcs) and minimum-total-length path packing absorbing all clean chains.
- `KGeodeticTuran/Routes.lean`: Packing geometry, acyclicity of `G[H]`, route position inequalities `(9)` and `(10)`, low/high points, and prefix/suffix/route uniqueness.
- `KGeodeticTuran/RouteSpace.lean`: Route-space coboundary linear algebra over `ℝ`, suffix-exchange induction, inequality `(11)`, equality extraction (`ExtremalPackingData`), and full proofs of **C2** (`extremal_size_exact`) and **C3** (`extremal_strongly_connected_and_div_unique`).
- `KGeodeticTuran/ClassifyModels.lean`: Exact bidegrees, edge counts, strong connectivity, `k`-geodecity, self-converseness isomorphisms, and pairwise non-isomorphism of `B_{k;r,t}`, `B'_{k;r,t}`, `C_{k;r}`, `D_{k;r}`, and `A_{2;r}`.
- `KGeodeticTuran/Classify.lean`: Exhaustive Case 1 (`D_* = 1, h = 0`) and Case 2 (`D_* = 0, h = 1`) classification and full proofs of **C4** (`classification_kr_plus_one_ge_three`) and **C5** (`classification_kr_plus_one_eq_two`).
- `KGeodeticTuran/Sanity.lean`: Affirmative and negative calibration tests for specification definitions in `Challenge.lean` plus explicit hypothesis-satisfiability witnesses for `C1`–`C6`.
- `KGeodeticTuran/Verify.lean`: Explicit `#print axioms` audit covering the explicitly listed declarations in `KGeodeticTuran/Verify.lean`.

## Prior Work and Antecedents

- James Tuite, Grahame Erskine, and Nika Salia, *Turán Problems for `k`-Geodetic Digraphs*, [arXiv:2102.04957v2](https://arxiv.org/abs/2102.04957) (2022); *Graphs and Combinatorics* **39**:25 (2023), `doi:10.1007/s00373-023-02619-x`. Introduces `ex(n; k)`, `G(n, k)`, Conjecture 10, the Section 2 Table 1 remark, and the odd-order `k = 2` classification (Theorem 15).
- James Tuite, *Extremal directed and mixed graphs*, PhD thesis, The Open University (2021), [oro.open.ac.uk/82741](https://oro.open.ac.uk/82741/), Chapter 10 (strongly connected `2`-geodetic odd-order Turán bounds and small-order extremizer counts).
- James Tuite and Grahame Erskine, *New Bounds on `k`-Geodetic Digraphs and Mixed Graphs*, *Trends in Mathematics* (Extended Abstracts EuroComb 2021), pp. 778–783, `doi:10.1007/978-3-030-83823-2_124`; James Tuite, *The structure of digraphs with excess one*, [arXiv:2109.14488](https://arxiv.org/abs/2109.14488), *On diregular digraphs with degree two and excess two*, [arXiv:1705.00075](https://arxiv.org/abs/1705.00075), and *Digraphs with degree two and excess two are diregular*, [arXiv:1703.08739](https://arxiv.org/abs/1703.08739); Slobodan Filipovski, Arnau Messegué, Josep M. Miret, and James Tuite, *There are no excess one digraphs*, [arXiv:2512.02827](https://arxiv.org/abs/2512.02827); and Zejun Huang and Zhenhua Lyu, *Extremal digraphs avoiding distinct walks of length 3 with the same endpoints*, [arXiv:2104.08498](https://arxiv.org/abs/2104.08498) (fixed-length walk-uniqueness contrast).
- F. Göring, *Short proof of Menger's Theorem*, *Discrete Mathematics* **219** (2000), 295–296, `doi:10.1016/S0012-365X(00)00088-1`. Source of the induction on the number of edges that `directed_vertex_menger` in `KGeodeticTuran/Menger.lean` adapts to prove the cut-to-paths direction of directed vertex Menger's theorem (used by C2 via `exists_min_path_packing`), as quoted in Vernitski (next entry), Section 5.2. The 2000 paper itself was not read.
- Alexei Vernitski, *The Settle proof assistant: we can formalise every lecture*, [arXiv:2612.05824v1](https://arxiv.org/abs/2612.05824v1) (2026). Section 5.2 describes Göring's proof, which deletes and contracts an edge; `directed_vertex_menger` in `KGeodeticTuran/Menger.lean` adapts this account to directed vertex cuts by deleting arcs only (used by C2 / `extremal_size_exact` via `exists_min_path_packing`).
- Zejun Huang and Chenxi Yang, *Extremal oriented graphs avoiding 1-subdivision of an in-star*, [arXiv:2405.12025](https://arxiv.org/abs/2405.12025); *Discrete Applied Mathematics* **385** (2026), 134–145, `doi:10.1016/j.dam.2026.01.011`; Zejun Huang and Zhenhua Lyu, *Extremal digraphs containing at most `t` paths of length 2 with the same endpoints*, [arXiv:2406.16101](https://arxiv.org/abs/2406.16101); *Discrete Applied Mathematics* **388** (2026), 1–10, `doi:10.1016/j.dam.2026.02.043`; and Honglin Wu, *On the `0`-`1` matrices whose squares are `0`-`1` matrices*, *Linear Algebra and its Applications* **432** (2010), 2909–2924, `doi:10.1016/j.laa.2009.12.033` (related fixed-length walk and forbidden-subdigraph Turán literature citing or bordering Tuite–Erskine–Salia).

## Build and Verification

```bash
lake build KGeodeticTuran Challenge Solution
lake build KGeodeticTuran.Sanity KGeodeticTuran.Verify
```

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
