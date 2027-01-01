# `KGeodeticTuran` Library Modules

Module map for the pure-kernel Lean 4 formalization of the `k`-geodetic Turán theorems (`C1`–`C6`):

- `Defs.lean`: All core definitions shared identically with `Challenge.lean`.
- `Basic.lean`: Walk combinators, reversal, isomorphism invariance, semidegrees, and `1 + k d⁺(u) ≤ n`.
- `LowerBound.lean`: Lower-bound digraph family `G(n, k)` (`lower_bound_attained`), `G_kr_edgeCount`, and `target.md` Theorem 3 / manuscript Theorem 6 (`C6`: `non_uniqueness_three_k`).
- `LinearBound.lean`: Distance-to-`V₀` `k`-coloring, heavy-arc counting, color variance bound, and `target.md` Theorem 1(1) / manuscript Theorem 1 (`C1`: `linear_error_upper_bound`).
- `CleanChains.lean`: Quantitative deficit bound, color-class stability, clean-chain extraction, and safe-arc endpoint sets `A, B` (`(P1)`–`(P3)`).
- `Menger.lean`: Self-contained pure-kernel proof of the cut-to-paths direction of directed vertex Menger's theorem (adapting F. Göring, *Short proof of Menger's Theorem*, *Discrete Math.* **219** (2000), 295–296, `doi:10.1016/S0012-365X(00)00088-1`, as quoted in Alexei Vernitski, `arXiv:2612.05824v1`, Section 5.2, to directed vertex cuts by deleting arcs; the 2000 paper itself was not read) and minimum-total-length path packing absorbing all clean chains.
- `Routes.lean`: Packing geometry, acyclicity of `G[H]`, route inequalities `(9)` and `(10)`, low/high points, and prefix/suffix/route uniqueness.
- `RouteSpace.lean`: Coboundary linear algebra over `ℝ`, suffix-exchange bound, inequality `(11)`, equality extraction (`ExtremalPackingData`), `target.md` Theorem 1(2) / manuscript Theorem 2 (`C2`: `extremal_size_exact`), and `target.md` Theorem 1(3) / manuscript Theorem 3 (`C3`: `extremal_strongly_connected_and_div_unique`).
- `ClassifyModels.lean`: Bidegrees, edge counts, strong connectivity, `k`-geodecity, self-converseness isomorphisms, and pairwise non-isomorphism of `B_{k;r,t}`, `B'_{k;r,t}`, `C_{k;r}`, `D_{k;r}`, and `A_{2;r}`.
- `Classify.lean`: Exhaustive Case 1 / Case 2 classification and `target.md` Theorem 2 / manuscript Theorems 4–5 (`C4`: `classification_kr_plus_one_ge_three`, `C5`: `classification_kr_plus_one_eq_two`).
- `Sanity.lean`: Affirmative and negative calibrations for specification definitions in `Challenge.lean` plus hypothesis-satisfiability witnesses for `C1`–`C6`.
- `Verify.lean`: Explicit `#print axioms` audit of the explicitly listed declarations in `KGeodeticTuran`.
