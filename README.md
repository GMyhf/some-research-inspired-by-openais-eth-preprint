# Some Research Inspired by OpenAI’s ETH Preprint

This repository collects nine papers on polynomial reconstruction, interpolation-based exact counting, and sparse interpolation. The counting papers study the algorithmic ideas in OpenAI’s [ETH preprint](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026), giving time upper bounds for specified machines and lower bounds for specified representations or executions.

**Author:** Chuhang Ding (Peking University). [AI contribution disclosure](AI_DISCLOSURE.md).

Each paper has its own directory. Papers 2 and 3 share a [Lean project](shared/reconstruction/README.md). [Cross-paper verification records](shared/README.md) are kept separately.

[Editorial editions (PDF and LaTeX)](EDITORIAL_EDITIONS.md) are available alongside the original verification editions and reuse the same Lean projects.

After changing a PDF, TeX source or README that a hash record covers, run `python check_release_hashes.py` to check `EDITORIAL_BUILDS.json` and the `SHA256SUMS.txt` manifests.

**Lean source inventory:** [18,175 tracked files and 1,565,753 physical lines](#lean-source-inventory), counted by repository path. See [declaration counts and audit scope](#lean-declaration-counts-and-audit-scope) for proof-environment statistics.

| Paper (PDF) | Directory | Lean verification |
| --- | --- | --- |
| [Optimal Degrees for Local Polynomial Reconstruction on the Boolean Cube](boolean-cube/paper/paper.pdf) | [Paper 1](boolean-cube/README.md) | [Theorem index](boolean-cube/FORMALIZATION_SCOPE.md) · [Verification record](boolean-cube/VERIFICATION.md) |
| [Rank lower bounds for node-dependent polynomial reconstruction in SAT counting](node-dependent-reconstruction/paper/paper_polynomial_recovery.pdf) | [Paper 2](node-dependent-reconstruction/README.md) | [Theorem index](shared/reconstruction/THEOREMS.md#rank-lower-bounds-for-node-dependent-polynomial-reconstruction) · [Verification record](shared/reconstruction/verification/full-replay/result.txt) |
| [Ternary Measurements for Paired Local Recovery](ternary-local-recovery/paper/paper_ternary_codes.pdf) | [Paper 3](ternary-local-recovery/README.md) | [Theorem index](shared/reconstruction/THEOREMS.md#ternary-measurements-for-paired-local-recovery) · [Verification record](shared/reconstruction/verification/full-replay/result.txt) |
| [A Root-Separation Barrier for Tensor-Interpolation SAT Algorithms](root-separation/paper/root_separation.pdf) | [Paper 4](root-separation/README.md) | [Theorem index](root-separation/THEOREMS.md) · [Verification record](root-separation/verification/result.txt) |
| [Rank-Budget Barriers for Interpolation Algorithms](rank-budget-barriers/paper/rank_budget_barriers.pdf) | [Paper 5](rank-budget-barriers/README.md) | [Theorem index](rank-budget-barriers/THEOREMS.md) · [Full declaration audit](rank-budget-barriers/verification/full-declaration-audit/README.md) |
| [Native Information and Nonlinear Reconstruction in Interpolation Counting](checked-retained-execution/paper/Paper6.pdf) | [Paper 6](checked-retained-execution/README.md) | [Theorem index](checked-retained-execution/THEOREMS.md) · [Verification record](checked-retained-execution/VERIFICATION.md) |
| [Exact Computation at Finite Precision: Algebraic Interfaces and Resource Bounds](paper-vii/Exact_Computation_at_Finite_Precision.pdf) | [Paper 7](paper-vii/README.md) | [Theorem map](paper-vii/verification/theorem-map.tsv) · [Verification scope](paper-vii/verification/SCOPE.md) |
| [Sharp Time Upper Bounds for Exact Counting of Bounded-Width CNFs](eth-sharp-upper-bounds/paper.pdf) | [Sharp upper bounds](eth-sharp-upper-bounds/README.md) | [Theorem correspondence](eth-sharp-upper-bounds/THEOREM_CROSSWALK.md) |
| [Sharp Sample Bounds for Sparse Interpolation on Prescribed Arithmetic Progressions](sparse-interpolation/paper/Grenet.pdf) | [Sparse interpolation](sparse-interpolation/README.md) | [Theorem index](sparse-interpolation/COVERAGE.md) · [Verification record](sparse-interpolation/VERIFICATION.md) |

## Optimal Degrees for Local Polynomial Reconstruction on the Boolean Cube

How much can arbitrary shared linear measurements reduce the degree needed to reconstruct data on the Boolean cube? The symmetric ternary construction achieves the optimal leading constant even among all rational measurement matrices.

[Read the paper (PDF)](boolean-cube/paper/paper.pdf) · [LaTeX source](boolean-cube/paper/paper.tex) · [Theorem index](boolean-cube/FORMALIZATION_SCOPE.md)

For a cube of dimension $q$, the budget is $2^q/q^\gamma$ shared measurements. Write $d_{q,\gamma}$ for the minimum under bit flips and coordinate permutations, $\delta_{q,\gamma}$ under bit flips alone, and $\eta_{q,\gamma}$ with unrestricted ternary measurements. Write $\eta^{\mathbb Q}_{q,\gamma}$ when arbitrary rational entries are allowed.

* **Theorem A.** The symmetric minimum is exactly a finite optimization over deleted Hamming-weight layers. The cost of deleting layer $j$ is $\binom{q}{j}$. The formalization treats arbitrary integer budgets and then specializes to the real-valued budget above.
* **Theorem B.** For every fixed real $\gamma>1/2$, as $q\to\infty$,
  $$d_{q,\gamma}^{\,2}/q=(2\gamma-1)\log q+\log(8/\pi)+o(1).$$
* **Theorem C.** For every fixed real $\gamma>1/2$, each of $\delta$, $\eta$ and $\eta^{\mathbb Q}$ satisfies
  $$\lim_{q\to\infty}\frac{b_{q,\gamma}^{\,2}}{q\log q}=2\gamma-1.$$
  Here $b$ denotes the chosen minimum. Section 7 proves the lower bound from the original half-cube condition using $g^{\mathsf T}Ph$ with $Ch=0$.
* **Equation (5).** All three minima satisfy the same second-order interval. Its width is $2\log\log q+O_\gamma(1)$ in squared degree divided by dimension. The exact second-order term is open for each of these models.

### Reproduce the Boolean-cube proofs

The project pins Lean 4.28.0 and its Mathlib revision. From the repository root, run

```powershell
cd boolean-cube
lake exe cache get
./verify.ps1 -LogDirectory ../boolean-cube-audit-runs
```

Run the verifier in PowerShell 7. It builds the complete paper project, then checks the axioms of the public theorems. For the build alone, run `lake build`. [Verification record](boolean-cube/VERIFICATION.md) · [AI disclosure](AI_DISCLOSURE.md)

## Rank lower bounds for node-dependent polynomial reconstruction in SAT counting

At each interpolation point, a factor can read its own group of variables and shared linear measurements of the other groups. The groups and measurements may change from one point to the next. The paper bounds how much measurement rank this freedom still requires, using determinants of submatrices and a count of the points where a variable’s source and target groups disagree.

On an infinite family of positive 2-CNF formulas in which each variable occurs at most three times, one call with a balanced layout requires $2^{\Omega(n^{2/3})}$ visits, for any number of interpolation points. The bound applies to a routine that enumerates all Boolean-reachable measurement tuples, visits the prescribed Taylor subsets with a pre-substitution degree charge $d_0\ge c_0n$ for a fixed $c_0>0$, and scans the assignments of a largest group. Here $n$ is the number of variables.

[Paper (PDF)](node-dependent-reconstruction/paper/paper_polynomial_recovery.pdf) · [LaTeX source](node-dependent-reconstruction/paper/paper_polynomial_recovery.tex) · [Lean theorem index](shared/reconstruction/THEOREMS.md#rank-lower-bounds-for-node-dependent-polynomial-reconstruction)

## Ternary Measurements for Paired Local Recovery

Each array entry is indexed by a pair of length-$q$ words. A receiver sees part of the array directly and must recover its output using measurements shared by all receivers. How many independent measurements suffice?

For a binary indexing alphabet over the rationals, the minimum rank at degree zero is $(4^q-1)/3$ for $q\ge 1$. At degree $q-2$ it is $q+\lceil q/2\rceil+2$ for $q\ge 2$. Both optima are attained using coefficients in $\{-1,0,1\}$. For example, at $q=3$, allowing degree one reduces the optimum from 21 measurements to 7.

[Paper (PDF)](ternary-local-recovery/paper/paper_ternary_codes.pdf) · [LaTeX source](ternary-local-recovery/paper/paper_ternary_codes.tex) · [Lean theorem index](shared/reconstruction/THEOREMS.md#ternary-measurements-for-paired-local-recovery)

## A Root-Separation Barrier for Tensor-Interpolation SAT Algorithms

How many products of local functions are needed to express a final model count? For each pin assignment on a cubic expander with $N$ vertices, the model count is a single bit recording whether every edge clause is satisfied. For the layouts covered by the full-group theorem, with alphabet size at least 27 and fixed positive expansion, any fixed signed sum recovering this bit needs $2^{\Omega(N/\sqrt{\log N})}$ products. Each product may choose its own retained coordinate.

Appendix C counts work in a specific execution. On sufficiently large simple cubic graphs, the specified sparse clause-network evaluator returns the exact count and performs at least $2^{N/(2\sqrt{\log_2 N})}$ digit updates at its root.

[Paper (PDF)](root-separation/paper/root_separation.pdf) · [LaTeX source](root-separation/paper/root_separation.tex) · [Lean theorem index](root-separation/THEOREMS.md)

## Rank-Budget Barriers for Interpolation Algorithms

This paper asks how much rank local interpolation data can retain when an algorithm combines them to recover a final value. It proves bounds for Hermite data at unequal precisions and for fixed affine combinations of local products across layouts. It also bounds the visits of a specified iterator when it enumerates only measurement tuples attainable on Boolean inputs.

Section 8 shows how one multiplication can recover the exact SAT count from two products of local functions. On the cloned input, both coordinates can come from one MAIN layout, both from one Appendix D packing, or one from each method. On the original uncloned input, levels 0 and 1 of a single Appendix D root suffice. Each local function reads only the signs in its assigned group. The linear evaluation cost applies to the terminal scan after preprocessing.

The current [full declaration audit](rank-budget-barriers/verification/full-declaration-audit/README.md) covers 674 modules, with 13,343 stored declaration rows and 8,911 theorem rows. It recompiled 31 modules, reused 643 verified objects, and freshly traversed all project declarations and their axiom dependencies. It found no project-defined axioms or sorryAx. [Section 8 replay](rank-budget-barriers/verification/section8-replay.json) · [LaTeX source](rank-budget-barriers/paper/rank_budget_barriers.tex) · [Reproduction instructions](rank-budget-barriers/README.md#reproduction)

## Native Information and Nonlinear Reconstruction in Interpolation Counting

Which information survives finite-precision interpolation, and how much does it cost to acquire the registers used for counting? The paper gives exact capacity results for specified decoder interfaces. For two prescribed probe orders, it also connects the returned value to the original CNF model count and bounds the measured steps of that same execution under explicit preparation, width and local cost assumptions.

[Paper (PDF)](checked-retained-execution/paper/Paper6.pdf) · [LaTeX source](checked-retained-execution/paper/Paper6.tex) · [Browse all Lean modules](checked-retained-execution/formal/module-index/README.md) · [Verification](checked-retained-execution/VERIFICATION.md)

## Exact Computation at Finite Precision: Algebraic Interfaces and Resource Bounds

This paper studies what finite-precision interfaces can compute and what their actual executions cost. The O2 theorem gives a two-way equivalence: under the stated source-table assumptions, the specified family of addressed values has a fixed polynomial-time evaluator exactly when exact Boolean witness counting is in FP. Section 30.14 gives an ordinary-machine exact counting bound for the clone layout numbered in input clause order, with a separate endpoint for the full high-precision word.

[Paper (PDF)](paper-vii/Exact_Computation_at_Finite_Precision.pdf) · [LaTeX](paper-vii/Exact_Computation_at_Finite_Precision.tex) · [Lean sources](paper-vii/formal/) · [Verification scope](paper-vii/verification/SCOPE.md) · [Abstract and introduction (revised PDF)](https://github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint/blob/b31d4b60847453e8f40d493470855064200d31c7/paper-vii/Exact_Computation_at_Finite_Precision.pdf#page=2)

## Sharp Time Upper Bounds for Exact Counting of Bounded-Width CNFs

The two rates come from [Appendix D of OpenAI's ETH preprint](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex). This note contributes a machine-level Lean formalization in a separate file-tape model, not a new asymptotic rate or a port to OpenAI's official Lean project.

For each fixed clause width, an ordinary file-tape machine computes the exact model count from canonical CNF bytes and uses polynomial visited-tape space. The time bound is a polynomial factor times $2^{O(n/\sqrt{\log n})}$ at fixed clause density and $2^{O(n\log\log n/\sqrt{\log n})}$ at arbitrary density. The general theorem uses the same machine for both regimes; the machine is chosen before the density constant.

[Paper (PDF)](eth-sharp-upper-bounds/paper.pdf) · [LaTeX](eth-sharp-upper-bounds/paper.tex) · [Lean theorem correspondence](eth-sharp-upper-bounds/THEOREM_CROSSWALK.md) · [Standalone Lean sources and replay instructions](eth-sharp-upper-bounds/rebuild/README.md)

A clean project replay on Lean 4.24.0 with pinned Mathlib built all 4,063 source modules. The [full declaration audit](eth-sharp-upper-bounds/rebuild/full-declaration-audit/README.md) checked 91,516 declaration rows, including 55,099 theorem declarations, and found only standard axiom dependencies. Counts include reused project modules. [Replay receipt](eth-sharp-upper-bounds/rebuild/receipt.json)

## Sharp sample bounds for sparse interpolation on prescribed arithmetic progressions

For polynomials with at most $t$ terms and unbounded degree, how many consecutive evaluations on a prescribed arithmetic progression determine the polynomial? Over a nonzero commutative ring with identity and torsion-free additive group, every progression with a non-zero-divisor step succeeds after $4t$ evaluations. For each such ring and step, some start requires all $4t$. The paper also determines the exact minimum for each rational normalized start.

[Paper (PDF)](sparse-interpolation/paper/Grenet.pdf) · [LaTeX source](sparse-interpolation/paper/Grenet.tex) · [Lean and reproduction instructions](sparse-interpolation/README.md) · [Full declaration audit](sparse-interpolation/verification/full-declaration-audit/README.md)

## Lean declaration counts and audit scope

These figures are taken from the audit record linked in each row. Some records cover frozen or historical builds; they are not a fresh audit of every tracked file in the current source inventory. A declaration count is a count of Lean declaration records in the indicated audit, generally keyed by module and declaration name. It can include private helpers and compiler-generated declarations. The theorem column counts Lean theorem declarations, not independent mathematical results or the number of prose claims covered. A named axiom check is a different metric.

**Standard only** means the transitive axiom dependencies in the recorded audit are limited to `propext`, `Quot.sound`, and `Classical.choice`: no project-defined axioms and no `sorryAx` dependency. The result applies only to the scope named in that row.

| Paper / recorded project scope | Declaration rows | Lean theorem declarations | Axiom audit | Evidence |
| --- | ---: | ---: | --- | --- |
| 1 · Boolean cube, full 37-module inventory | 865 | 733 | Standard only | [Full audit](boolean-cube/verification/full-declaration-audit/README.md) |
| 2 and 3 · Shared core and both paper-specific layers, 124 modules | 4,295 | 3,066 | Standard only | [Shared audit and layer breakdown](shared/reconstruction/verification/full-declaration-audit/README.md) |
| 4 · Root separation, full 189-module inventory | 4,805 | 3,295 | Standard only | [Full audit](root-separation/verification/full-declaration-audit/README.md) |
| 5 · Rank-budget barriers, current 674-module stored-declaration audit | 13,343 | 8,911 | Standard only | [Full audit](rank-budget-barriers/verification/full-declaration-audit/README.md) · [Build and audit receipt](rank-budget-barriers/verification/full-declaration-audit/receipt.json) |
| 6 · Retained execution, historical R119 Main route, 3,136 modules | 61,873 | 32,494 | Standard only | [Route audits](checked-retained-execution/VERIFICATION.md#verification-of-r119) |
| 6 · Retained execution, historical R119 Binary route, 1,483 modules | 32,264 | 16,890 | Standard only | [Route audits](checked-retained-execution/VERIFICATION.md#verification-of-r119) |
| 7 · Exact computation, frozen 8,878-module baseline | 188,876 | 113,273 | Standard only | [Baseline receipt](paper-vii/verification/strict_audit_receipt.json) · [Current claim-level evidence](paper-vii/verification/claims/README.md) |
| 8 · Sparse interpolation, 47 paper modules + 1 editorial module | 839 | 721 | Standard only | [Full audit](sparse-interpolation/verification/full-declaration-audit/README.md) |
| 9 · Sharp ETH upper bounds, 4,063-module standalone replay | 91,516 | 55,099 | Standard only | [Full audit](eth-sharp-upper-bounds/rebuild/full-declaration-audit/README.md) |

- **Separate replay scopes.** Paper 1's 165 named checks and earlier inventory of 216 public theorem declarations use different inclusion criteria from its full audit. Paper 6's current C1 and J8 replays separately report 461 / 232 and 135 / 28 declaration / theorem rows. Paper 7's integrated claim modules have their own receipts; the frozen row does not count the entire current source tree. Paper 8's paper-only audit accounts for 837 declaration rows and 719 theorem rows; the one-module editorial check adds two theorem rows. Paper 9's later [official-interface crosswalk](eth-sharp-upper-bounds/THEOREM_CROSSWALK.md#checked-transport) is separate from the standalone inventory.
- **Paper 5’s historical count.** The [earlier 643-module audit](rank-budget-barriers/verification/joint-kernel.txt) counted 12,664 declarations and 8,370 theorem declarations with the merged-environment owner filter. The current row also counts the stored variants whose names resolve to a different owner; the two counting scopes are not interchangeable.
- **No repository-wide total is implied.** Independent paper projects are not deduplicated across papers. The two Paper 6 routes overlap, and Paper 9's standalone closure includes reused project modules. Do not add these rows to infer a unique repository declaration count.
- **Verification and coverage differ.** The linked records describe each clean or incremental replay and its axiom policy. The paper-specific theorem maps describe correspondence with the mathematical claims.

## Lean source inventory

The table counts every tracked regular file whose path ends in `.lean` in the [source snapshot `b31d4b6`](https://github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint/tree/b31d4b60847453e8f40d493470855064200d31c7). A physical line is a newline-terminated line or the final nonempty line segment without a newline. Blank lines, comments and Lean build configuration files count. Paths are the unit of counting, so copies in separate projects or replay directories are retained. Untracked build objects, external dependencies not committed here, and Lean source inside archives are excluded.

| Repository directory | Tracked `.lean` files | Physical lines |
| --- | ---: | ---: |
| [Boolean cube](boolean-cube/) | 39 | 6,107 |
| [Node-dependent reconstruction](node-dependent-reconstruction/) | 11 | 1,439 |
| [Ternary local recovery](ternary-local-recovery/) | 7 | 1,247 |
| [Shared proof sources](shared/) | 107 | 18,735 |
| [Root separation](root-separation/) | 190 | 26,633 |
| [Rank-budget barriers](rank-budget-barriers/) | 676 | 78,056 |
| [Retained execution](checked-retained-execution/) | 3,207 | 345,281 |
| [Exact computation](paper-vii/) | 9,197 | 690,449 |
| [Sparse interpolation](sparse-interpolation/) | 49 | 6,777 |
| [Sharp ETH upper bounds](eth-sharp-upper-bounds/) | 4,692 | 391,029 |
| **Repository total** | **18,175** | **1,565,753** |

These are source-tree metrics, not counts of independent proofs or recompiled modules. In particular, Papers 2 and 3 share a proof project, and the upper-bound directory includes reused source files. The audit table above gives a separate measure.

## Lean source layout

Each paper has its own Lean entry point or existing shared core. The current proof modules are registered in the papers’ normal builds; section-specific logs and historical reproductions are retained as verification evidence.

## Contact

<dingchuhang26@stu.pku.edu.cn>
