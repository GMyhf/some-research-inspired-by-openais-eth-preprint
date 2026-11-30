# CP131 retained O2 and external lower-bound boundary

Status: independent source-level checks; no whole-project kernel or all-declaration result is implied.

## O2: exact scope and both directions

| Manuscript obligation | Lean declaration(s) | Checked statement boundary |
|---|---|---|
| There is one fixed O1 interface for exact Boolean witness counting. | `CountCompiler.IsCount`, `CountCompiler.complete`, `NativeValueOracle.Common.original` | Fixed canonical checker and parsimonious reductions; check the encoding, not just the name #P. |
| A new packet and later immutable coordinate can be obtained with at most one counting layer. | `NativeValueOracle.Common.original`, `NativeValueOracle.Common.full` | Upper bound via fixed witness counter and threshold words; no necessity of a query for each packet. |
| One fixed O2 suffices for the addressed family. | `NativeValueOracle.Common.original`; `NativeValueOracle.Addresses.Scope.all` and `SourceTables` | A tagged family of twelve addressed value classes. Original source evaluators, local interpolation data and membership tests are supplied uniformly on the declared legal public interface. Not arbitrary graphs with unpaid geometry/preprocessing. |
| If #P counting is in FP, this family has a physical fixed polynomial-time printer. | `NativeValueOracle.Addresses.all_iff` reverse direction and component `Family.join_fp` endpoints | Fixed ordinary machinery on legal files rather than separate machines per input. Clock measured on encoded words. |
| A physical polynomial-time evaluator for the same family implies #P counting is in FP. | `NativeValueOracle.Addresses.all_iff` forward direction, `CNFRoot.implies`, `CNFRoot.fixed_iff`, `CountFP.CountsInFP` | Project the canonical root tag and compose the fixed root reduction. The 3-CNF fixed-density embedding preserves exact count including unused variables; `NativeValueFixedDensity` and `NativeValueCNFRootVerify` handle enough residue bits and actual canonical count field. |
| Explicit addressed lists. | `NativeValueOracle.Common.full`, `NativeValueAddressList` | Inputs are explicit framed lists whose actual size is charged, not implicit lists of exponential length. |

The theorem does not assert that any addressed value other than the distinguished root is #P-hard, or that O2 is complete for a two-layer counting class. Treat Chapter 25's local finite-identity and protocol claims as scoped results, not a substitute for Chapter 30's tagged family.

## External quantitative G3 source and local transfer

Primary source pinned to OpenAI Math commit `3344da59991ed94f9ba711217b29c1d760badfa6`:
* Theorem 1.1: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L51
* Sparse-support corollary: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L298-L321

The external theorem supplies an absolute positive constant, a threshold depending only on characteristic, all sufficiently large orders, formal degree-N components, arbitrary-degree intermediate gates, and the Zariski closure over the algebraic closure of the coefficient field. HC permits every characteristic; the permanent excludes characteristic two. The sparse conclusion is existential at each sufficiently large order with independent variables on the allowed arcs/edges; it is not universal over sparse supports and is not a uniform efficient generator. Its stronger ports-only stretched bound is not silently imported. Public upstream Lean documents a different, weaker scope: superpolynomial exact arithmetic circuit size. The quantitative degree-component-border source above is attributed as an external mathematical result.

The local formal weighted identity holds in every commutative semiring. Use indeterminates, not pointwise polynomial functions over a finite field, and then instantiate at the algebraic closure. `GraphExactThree.Graph.weighted` and `GraphExactThree.Graph.zero_specialization` identify the full-support Hamiltonian polynomial and its restrictions. `GraphExactThree.sparse_hamiltonian` and `sparse_permanent` retain the supported polynomial identities and width/occurrence scope. `GraphExactThree.ordinary_border` converts the affine-leaf DAG at fixed degree and includes its coefficient image in the ordinary variable/scalar circuit image before taking the Vanishing/Border relation. For s≥1, the conversion fee (4g+4)s+2g+1 is at most (6g+5)s; a size-zero free affine leaf has zero degree-N component for N≥2, so it does not approximate a nonzero polynomial. `GraphExactThree.Graph.family_transfer` composes the concrete complete-HC formula size with the eventual numerical inequality already comparing the source lower bound to fee times gates. For sparse/permanent alternatives use the generic `GraphExactThree.transfer` with the matching size sandwich; this is not an unconditional import of the external theorem into Lean.

Independent scope check: all 82 explicitly unverified contemporary G3 source names and eleven root scanner drafts are absent from the frozen 4.24 formal module inventory. Preserve the sixteen exact known `GraphExactThree*` modules with their separate scoped prior verification; one is needed by `EscapeSparseRate`. The entire current source dependency graph is statically closed with 8,878 modules and 16,048 local edges. Do not install any archived dev source as a fallback. The v12 Chapter 17 mask-rank theorem also has label G3 and is retained.

Original CP131 Chapter 21's three final subsections are retained in the independent G3 source excerpt and excluded from the candidate's release assertions. No original archive bytes were changed.
