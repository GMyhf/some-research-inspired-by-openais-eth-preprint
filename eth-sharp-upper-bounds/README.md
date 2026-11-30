# Sharp upper bounds for interpolation-based exact counting

Chuhang Ding, Peking University
[Short note (PDF)](paper.pdf) · [LaTeX](paper.tex)

This directory contains the Lean formalization of two sharp running-time upper bounds for exact counting on canonical bounded-width CNF inputs.

| Result | Lean endpoint | Verification |
| --- | --- | --- |
| Fixed clause density (T1) | [`SharpETH.Fixed.ConcreteNative.sharp_fixed_density`](T1/integrator/SharpFixedDensityEndpoint.lean) | [Replay A](T1/verification/fixed-final-qa/fresh-a/receipt.json), [Replay B](T1/verification/fixed-final-qa/fresh-b/receipt.json) |
| General density and every fixed-density class on one machine (T2) | [`SharpETH.Ordinary.t2_fully_native_both`](T2/FINAL/T2FullyNativeBoth/T2FullyNativeBoth.lean) | [Strict replay receipt](AUDIT/FINAL_FRESH/receipt.json) |

See the [statement map](THEOREM_CROSSWALK.md) for quantifiers, the exact canonical input format, and resource bounds. The replay used Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`), Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and the pinned CP74 local prerequisite objects. The [replay notes](AUDIT/REPLAY_SCOPE.md) and [loader inventory](T2/SOURCE_OVERLAY/source-overlay-report.json) identify those prerequisites. The directory preserves the checked sources and receipts; it is not a standalone copy of their full dependency closure.

AI assistance: Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.
