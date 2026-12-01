# Full declaration and axiom audit

**674 project modules, 13,343 stored declaration rows, 8,911 theorem rows, 13,295 distinct names.** Zero project-defined axioms; the transitive dependency union is only `propext`, `Quot.sound` and `Classical.choice`. No `sorryAx`.

The exact owned set is the union of [both source manifests](../modules.sha256) ([second manifest](../current-section-modules.sha256)). The audit loads the stored kernel declarations, including private declarations and generated kernel declarations, and follows the types and proof bodies of all reachable constants. When two modules store the same name, it visits the stored variants rather than relying on whichever one the merged environment selects. Imported third-party declarations are followed for axiom dependencies but are not included in the counts. Each row is one (module, name), not a separate mathematical result.

The recorded run recompiled all 31 current-section modules with warnings as errors on Lean 4.24.0. It reused the 643 previously compiled project objects after checking their archived sources and successful replay records against the current source byte identities. The external dependencies were reused at their nine recorded Git revisions. The joint declaration and axiom traversal itself ran anew across all 674 modules. This is **not** a cold recompile of all 674. The separate uncloned-register precision check passed and is not counted as a project source.

Run `python verify.py --logs ./replay` from the paper folder after preparing the pinned dependencies as described in the paper [README](../../README.md). The optional log directory retains the generated Lean audit, module counts, declaration rows, summary and audit log. The [historical joint audit](../joint-kernel.txt) counted 12,664 declarations and 8,370 theorems from the 643-module merged environment using its original owner filter; it is preserved, not used as the current pass result. On that same 643-module input the current counting method finds 12,707 declaration rows and 8,413 theorem rows, because it also counts the 43 stored rows not assigned to their module by that merged-environment filter.

- [Audit output](Audit.log) · [Build and audit receipt](receipt.json)
- [Counts by module](module-counts.tsv) · [Stored declarations by module](declarations-by-module.tsv)
