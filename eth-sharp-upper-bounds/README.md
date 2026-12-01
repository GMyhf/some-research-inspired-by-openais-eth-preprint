# Sharp upper bounds for interpolation-based exact counting

Chuhang Ding, Peking University
[Short note (PDF)](paper.pdf) · [LaTeX](paper.tex)

This directory contains the Lean formalization of two sharp running-time upper bounds for exact counting on canonical bounded-width CNF inputs.

| Result | Lean endpoint | Verification |
| --- | --- | --- |
| Fixed clause density (T1) | [`SharpETH.Fixed.ConcreteNative.sharp_fixed_density`](rebuild/src/SharpFixedDensityEndpoint.lean) | [Replay A](T1/verification/fixed-final-qa/fresh-a/receipt.json), [Replay B](T1/verification/fixed-final-qa/fresh-b/receipt.json) |
| General density and every fixed-density class on one machine (T2) | [`SharpETH.Ordinary.t2_fully_native_both`](rebuild/src/T2FullyNativeBoth.lean) | [Strict replay receipt](AUDIT/FINAL_FRESH/receipt.json) |

See the [statement map](THEOREM_CROSSWALK.md) for quantifiers, the exact canonical input format, and resource bounds. The [standalone replay](rebuild/README.md) contains the locked source dependency closure, including the historical `OfficialDensity` module. It rebuilds all project modules with Lean 4.24.0 and the pinned Mathlib dependencies, then checks the axioms of both endpoint theorems. The endpoint links open the current standalone source project. The T1/T2 source trees remain historical reproduction inputs. The receipts in the table above are earlier targeted replays; their prerequisite records are preserved in the [historical replay notes](AUDIT/REPLAY_SCOPE.md).

AI assistance: Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.
