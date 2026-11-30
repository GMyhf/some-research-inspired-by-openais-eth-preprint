# Clean source replay

This standalone source tree contains the transitive project dependencies of
`SharpETH.Fixed.ConcreteNative.sharp_fixed_density` and
`SharpETH.Ordinary.t2_fully_native_both`. The two endpoint sources retain the
exact bytes of the published version. The lock names every project module, its
source SHA-256 and direct imports; it does not refer to a private workspace.
The tree contains no Lean objects. `OfficialDensity` is the historical project
module of that name, not an instruction to build a separate upstream project.

Install Git, Python 3.9 or newer, and elan. From this directory:

```text
elan toolchain install leanprover/lean4:v4.24.0
python cold.py --deps .third-party/mathlib --build .clean-project --jobs 8
```

The output directory must be new or empty. By default the driver may download
the third-party Mathlib cache for the exact pinned commit. To build Mathlib
from source as well, add `--from-source-mathlib` and specify a fresh dependency
directory. Both modes compile all locked project modules from source, with
warnings treated as errors. No previously built Paper7, T1 or T2 object is
accepted on the search path. Leave the output directory in place for logs, or
choose a different empty path for another run.

`receipt.json` reports pass/fail/block counts and endpoint axiom results;
`results.jsonl` records source, newly built object and log hashes per module.
Fresh object hashes may depend on the compiler platform or paths. Compare
source hashes against the lock instead of expecting historical object bytes.
This verifies the independent T1/T2 machine and timing claims. It neither
requires nor claims integration into an external Comparator environment.