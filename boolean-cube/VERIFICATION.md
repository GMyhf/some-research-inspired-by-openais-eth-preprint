# Verification

See the [full declaration audit](verification/full-declaration-audit/README.md) for the complete kernel inventory. The older public-theorem and named-check scopes are recorded below.

Lean 4.28.0 checked the formalization on Windows. The [toolchain pin](lean-toolchain) and [Lake manifest](lake-manifest.json) specify the versions, including Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

The clean build recorded below compiled all 24 baseline library modules and 13 supplements from source with `-DwarningAsError=true`, using cached objects for the pinned upstream dependencies. The later audit run reused those 37 Paper I objects and ran both axiom audits with the same flag.

* [Clean build log](verification/build.log)
* [Lean version](verification/toolchain.log)
* [Checked dependency revisions](verification/dependency-pins.txt)
* [Original named-axiom record](verification/axioms.log)
* [Named-axiom rerun](verification/named-axioms.txt)
* [Transitive axiom inventory for all public library theorems](verification/theorem-axioms.tsv)
* [SHA-256 hashes of the clean build inputs](verification/source-sha256.txt)
* [SHA-256 hashes of the later audit inputs](verification/audit-input-sha256.txt)
* [Clean build and named-audit result](verification/result.txt)
* [Later audit result](verification/audit-result.txt)

The [baseline audit](Audit.lean) names 76 declarations, including Theorems A, B and C, both inequalities in (5), and the unrestricted certificates and finite row-count bounds. The supplement files name another 89. The verifier checks that all 165 reports match the requested names. This list includes selected definitions as well as theorems.

The second audit imports all 37 library modules and uses their declaration ownership in Lean's environment to enumerate all 216 public theorem declarations, including Lean-generated public equations. Each row records the declaration's module, name, and transitive axioms, including dependencies reached through definitions and private proof helpers. This inventory and the named list overlap and have different inclusion criteria. Both audits allow only `propext`, `Classical.choice` and `Quot.sound`. The verifier also scans the baseline, the audit file and the supplements for proof placeholders and trust overrides.

Use the [README](README.md) commands to reproduce the build and audit. The PDF can be rebuilt with `tectonic paper.tex` in the [paper directory](paper/).
