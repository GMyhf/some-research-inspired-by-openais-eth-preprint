# Shared Lean project for Papers 2 and 3

The two papers share one pinned Lean project, test suite, and verification record. The manuscripts and paper-specific Lean proofs live in their respective paper directories.

| Preprint | Main result |
| --- | --- |
| [Rank lower bounds for node-dependent polynomial reconstruction in SAT counting](../../node-dependent-reconstruction/paper/paper_polynomial_recovery.pdf) · [TeX](../../node-dependent-reconstruction/paper/paper_polynomial_recovery.tex) | For physical-variable layouts that can vary at each interpolation point, principal-submatrix and mismatch inequalities bound the ranks of the actual measurements. On a bounded-occurrence graph family they give visit lower bounds for the specified counting routine. |
| [Ternary Measurements for Paired Local Recovery](../../ternary-local-recovery/paper/paper_ternary_codes.pdf) · [TeX](../../ternary-local-recovery/paper/paper_ternary_codes.tex) | A central sender attains the binary minimum ranks $(4^q-1)/3$ at degree zero and $q+\lceil q/2\rceil+2$ at degree $q-2$. For each fixed even alphabet size $r$, the optimal degree-zero measurement fraction tends to $(r-1)/(2r-1)$. |

For the first paper's execution bound, the layout is balanced. The routine visits all Boolean-reachable measurement tuples at every node, all Taylor subsets of size at most $\min(N,\lfloor d_0R/Q\rfloor)$ at a chosen node, and all assignments of a largest group at a chosen partition. Here $d_0\ge c_0N$ is the degree charged before substitution for a fixed $c_0>0$, not the degree of the simplified univariate polynomial. The bounds concern one such interpolation call. The second paper studies the full paired array with side information at each slot. Its exact binary endpoint results permit measurements across swap orbits.

## Read and reproduce the proofs

The [theorem index](THEOREMS.md) maps manuscript statements to source declarations. Install Elan, Git and Python 3. From this directory, run:

```sh
python verify.py --logs ./replay
```

From either paper directory, use `python ../shared/reconstruction/verify.py --logs ./replay` instead. The log path is relative to the calling directory. If `--logs` is omitted, the default is `./replay`.

The verifier uses Lean 4.24.0 and the [pinned dependency revisions](formal/lake-manifest.json). On first use Lake fetches the dependencies and the verifier requests the Mathlib cache if it is absent. Lake builds the 106 shared modules, 11 Paper 2 supplements and 7 Paper 3 supplements from their published source directories. It resolves imports between them in the same workspace, treats warnings as errors and can reuse up-to-date build outputs on subsequent runs.

The verifier enumerates the public theorem declarations in all 124 modules, including Lean-generated public equations, and runs `#print axioms` for each declaration. It also checks all local declarations for new or unexpected transitive axioms. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. The replay directory contains the build log, declaration list, axiom output, source hashes and result. [Full replay and statement comparison](verification/full-replay/README.md). The [historical verification record](verification/result.txt) covers the original shared project.

The [exact finite checks](tests) reproduce the examples in the papers. Install the Python dependency in [requirements.txt](tests/requirements.txt) before running the scripts. The additional finite-field checker evaluates the binary-valued encoder against the original recovery equations in characteristic two.

## Research status and attribution

See the repository-wide [contribution disclosure](../../AI_DISCLOSURE.md).
