# Full declaration and axiom audit

The standalone public source closure has **4,063 modules, 91,516 declarations, and 55,099 theorem declarations**. These figures include reused project modules, not only declarations first written for this paper. One module has no stored declarations. The audit is not a build of OpenAI’s official Lean project.

All project declaration rows were checked as roots of the kernel axiom-dependency
audit. The union of dependencies is exactly `propext`, `Quot.sound`, and
`Classical.choice`. No project-defined axiom or `sorryAx` dependency was found.

The counts are by *(module, declaration name)* in the imported module object
tables, including private and compiler-generated declarations. There are
91,326 distinct names in those tables. For 194 rows not owned by their
original module in the merged environment, the audit also starts from the
actual stored type and proof or definition body, rather than looking up the
merged name alone. The theorem column counts Lean theorem declarations, not
independent mathematical results. Third-party module declarations are not counted.

## Evidence and replay

- [Lean audit](AuditStoredBodies.lean) and [audit log](AuditStoredBodies.log)
- [Counts per module](module-counts.tsv) and [declarations by module](declarations-by-module.tsv)
- [Earlier source replay](../receipt.json) and [machine-readable audit summary](receipt.json)

The audit used Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and the existing clean project replay objects, verified against the public source lock and per-module object hashes.

Run the [clean source replay](../README.md). Include the resulting project object directory and the pinned dependency library directories used by the replay on `LEAN_PATH`.

From this directory, with those objects and dependency libraries on
`LEAN_PATH`, run:

```sh
lean -j1 -s65536 -DwarningAsError=true AuditStoredBodies.lean
```

The audit writes both TSV files in its working directory; use a scratch
directory containing a copy of the script to leave the published files intact.
Line order may depend on Lean's import order. Compare rows and totals.
