# Optimal Degrees for Local Polynomial Reconstruction on the Boolean Cube

Chuhang Ding (Peking University)

[PDF](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [AI disclosure](../AI_DISCLOSURE.md)

[Lean source](BooleanCube/) · [Theorem index](FORMALIZATION_SCOPE.md) · [Verification record](VERIFICATION.md) · [Lean coverage map](supplements/COVERAGE.md)

Run from this directory with Git and the pinned Lean toolchain (for example, through Elan).

~~~sh
lake exe cache get
lake build
~~~

The default build compiles the complete project, including all 13 section modules, with Lean warnings treated as errors. The section modules are stored beside the package entry point and retain their Lean module names.

For the complete recorded verification, run the following in PowerShell 7 after `lake exe cache get`. This also runs the default build.

~~~powershell
./verify.ps1 -LogDirectory ../boolean-cube-audit-runs
~~~

The verifier checks the dependency pins and runs two axiom audits. It checks 165 specified declarations and independently enumerates every public theorem declaration, including generated equations, in the 37 library modules. It also records SHA-256 digests. Use a fresh checkout for a clean paper-source build with an existing dependency cache. `lake env lean Audit.lean` remains available for the baseline list alone.
