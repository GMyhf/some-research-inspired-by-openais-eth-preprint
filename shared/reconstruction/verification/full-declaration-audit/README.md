# Full declaration and axiom audit

Node-dependent reconstruction and ternary local recovery: **124 modules, 4,295 declaration rows, 3,066 theorem declarations**.

| Source layer | Modules | Declaration rows | Theorem rows |
| --- | ---: | ---: | ---: |
| shared | 106 | 3,850 | 2,719 |
| paper2 | 11 | 215 | 181 |
| paper3 | 7 | 230 | 166 |

The audit counts stored *(module, declaration name)* rows, including Lean-generated and
private declarations. A theorem declaration is not necessarily a separate
mathematical result. Imported third-party declarations are not counted.
The 6 rows whose name resolves to another owner in the merged environment
are additionally checked from their actual stored type and body.
The dependency union contains only `propext`, `Quot.sound`,
and `Classical.choice`. No project-defined axiom or `sorryAx` dependency was found.

- [Audit implementation](Audit.lean) · [Raw log](Audit.log) · [Machine-readable receipt](receipt.json)
- [Counts per module](module-counts.tsv) · [All declaration rows](declarations-by-module.tsv)

## Reproduction

Build the shared reconstruction project with both paper targets, using the existing pinned toolchain and Mathlib. The two papers retain their own proof directories. The recorded audit used Lean 4.24.0 and the existing verified
project objects; the audit itself is a fresh kernel declaration traversal.
With the pinned project and dependency objects on `LEAN_PATH`, copy the
audit into a scratch directory and run:

```sh
lean -j1 -s65536 -DwarningAsError=true Audit.lean
```

The audit emits the two TSV files in its working directory.
