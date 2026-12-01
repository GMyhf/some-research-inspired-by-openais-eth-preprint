# Full declaration and axiom audit

Common-matching and root separation: **189 modules, 4,805 declaration rows, 3,295 theorem declarations**.

The audit counts stored *(module, declaration name)* rows, including Lean-generated and
private declarations. A theorem declaration is not necessarily a separate
mathematical result. Imported third-party declarations are not counted.
The 9 rows whose name resolves to another owner in the merged environment
are additionally checked from their actual stored type and body.
The dependency union contains only `propext`, `Quot.sound`,
and `Classical.choice`. No project-defined axiom or `sorryAx` dependency was found.

- [Audit implementation](Audit.lean) · [Raw log](Audit.log) · [Machine-readable receipt](receipt.json)
- [Counts per module](module-counts.tsv) · [All declaration rows](declarations-by-module.tsv)

## Reproduction

Build from the paper formal directory with its pinned Lean toolchain and Mathlib. The recorded audit used Lean 4.24.0 and the existing verified
project objects; the audit itself is a fresh kernel declaration traversal.
With the pinned project and dependency objects on `LEAN_PATH`, copy the
audit into a scratch directory and run:

```sh
lean -j1 -s65536 -DwarningAsError=true Audit.lean
```

The audit emits the two TSV files in its working directory.
