# Ternary Measurements for Paired Local Recovery

Chuhang Ding (Peking University)

[PDF](paper/paper_ternary_codes.pdf) · [LaTeX source](paper/paper_ternary_codes.tex) · [AI disclosure](../AI_DISCLOSURE.md)

[Full declaration audit](../shared/reconstruction/verification/full-declaration-audit/README.md) · [Paper proof sources](formal/) · [Shared Lean core](../shared/reconstruction/formal/) · [Theorem index](../shared/reconstruction/THEOREMS.md#ternary-measurements-for-paired-local-recovery) · [Verification record](../shared/reconstruction/verification/full-replay/result.txt) · [Walsh formalization](supplements/SCOPE_WALSH.md) · [Bareiss execution formalization](supplements/SCOPE_GAUSSIAN.md)

From this directory, run the shared verifier with Elan, Git and Python 3 installed:

```sh
python ../shared/reconstruction/verify.py --logs ./replay
```

This builds and audits the shared core and both papers’ own source modules, with warnings treated as errors. See the [shared reproduction instructions](../shared/reconstruction/README.md) for dependency setup, audit scope and the separate finite tests.
