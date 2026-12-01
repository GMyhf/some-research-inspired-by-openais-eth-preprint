# Full declaration and axiom audit

The paper project has **47 modules, 837 declarations, and 719 theorem declarations**. The separate editorial check adds one module and two theorem declarations. The supplied logs and TSV files include both, for 48 modules, 839 declarations, and 721 theorem declarations.

All project declaration rows were checked as roots of the kernel axiom-dependency
audit. The union of dependencies is exactly `propext`, `Quot.sound`, and
`Classical.choice`. No project-defined axiom or `sorryAx` dependency was found.

The counts are by *(module, declaration name)* in the imported module object
tables, including private and compiler-generated declarations. There are
834 distinct names in those tables. For 5 rows not owned by their
original module in the merged environment, the audit also starts from the
actual stored type and proof or definition body, rather than looking up the
merged name alone. The theorem column counts Lean theorem declarations, not
independent mathematical results. Third-party module declarations are not counted.

## Evidence and replay

- [Lean audit](AuditStoredBodies.lean) and [audit log](AuditStoredBodies.log)
- [Counts per module](module-counts.tsv) and [declarations by module](declarations-by-module.tsv)
- [Earlier source replay](../../VERIFICATION.md) and [machine-readable audit summary](receipt.json)

The audit used Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and the source-verified independent replay objects plus a fresh build of `EditorialDegree.lean`.

Use the [source replay instructions](../../README.md#reproduce-the-checks) for the 47 paper modules. Copy [EditorialDegree.lean](../EditorialDegree.lean) into your scratch directory. With the paper objects and the same dependencies on `LEAN_PATH`, run `lean -DwarningAsError=true -o EditorialDegree.olean EditorialDegree.lean` there. Then include that output directory on `LEAN_PATH` as well.

From this directory, with those objects and dependency libraries on
`LEAN_PATH`, run:

```sh
lean -j1 -s65536 -DwarningAsError=true AuditStoredBodies.lean
```

The audit writes both TSV files in its working directory; use a scratch
directory containing a copy of the script to leave the published files intact.
Line order may depend on Lean's import order. Compare rows and totals.
