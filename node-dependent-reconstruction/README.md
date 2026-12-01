# Rank Lower Bounds for Node-Dependent Polynomial Reconstruction in SAT Counting

Chuhang Ding (Peking University)

[PDF](paper/paper_polynomial_recovery.pdf) · [LaTeX source](paper/paper_polynomial_recovery.tex) · [AI disclosure](../AI_DISCLOSURE.md)

[Full declaration audit](../shared/reconstruction/verification/full-declaration-audit/README.md) · [Paper proof sources](formal/) · [Shared Lean core](../shared/reconstruction/formal/) · [Theorem index](../shared/reconstruction/THEOREMS.md#rank-lower-bounds-for-node-dependent-polynomial-reconstruction) · [Verification record](../shared/reconstruction/verification/full-replay/result.txt) · [Section 4 Lean coverage](supplements/SCOPE.md)

From this directory, run the shared verifier with Elan, Git and Python 3 installed:

```sh
python ../shared/reconstruction/verify.py --logs ./replay
```

This builds and audits the shared core and both papers’ own source modules, with warnings treated as errors. See the [shared reproduction instructions](../shared/reconstruction/README.md) for dependency setup, audit scope and the separate finite tests.
