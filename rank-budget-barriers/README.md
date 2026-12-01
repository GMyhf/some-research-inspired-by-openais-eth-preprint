# Rank-Budget Barriers for Interpolation Algorithms

The paper studies how much rank a prescribed interpolation procedure can recover from local data. It proves bounds for nonuniform Hermite jets, attainable Boolean measurements, affine combinations across layouts and the literal root loop of the printed Appendix D evaluator.

[Paper (PDF)](paper/rank_budget_barriers.pdf) · [LaTeX source](paper/rank_budget_barriers.tex) · [Theorem index](THEOREMS.md) · [Kernel audit](verification/joint-kernel.txt)

## Results and scope

Sections 11 and 18 give the literal root-visit bound for **every** physical packing satisfying the source collision inequality and **every** pin input to that same packing, under the stated graph and parameter hypotheses. It also proves that the printed conditional-expectation method satisfies the inequality for any minimizing tie rule. The [same-agenda theorem](formal/P5OverlayD1ValueAndVisits.lean) joins the lower bound and correct count residue on that root. Section 18.1 carries the same direct MAIN rank witness from the window for the input-degree bound $3n-2$, computed from the actual factor scopes, to the window for the source cap $3n$.

Section 8 proves the cross-method product and the two-MAIN and two-D products on a single layout of the respective method. On the original uncloned D input the two groups use active levels 0 and 1 of the same root. For every pin assignment their product is the natural-number model count. The local operands are the arbitrary group functions allowed in Section 8. The linear scan fee covers evaluation of the prepared group operands. Obtaining those operands from particular original jets or child contractions is outside this result. The high-order sparse MAIN rank argument uses the proved terminal parity. The source fixed-density bit-time upper bound and the existence of expander families are cited external results. The lower bound counts visits of the literal evaluator.

## Reproduction

Install the Lean toolchain specified in [formal/lean-toolchain](formal/lean-toolchain). With Python 3, Git and Lake available, run the following commands from this paper's directory.

```sh
cd formal
lake exe cache get
cd ..
python verify.py
```

The verifier checks the 643-source baseline and the post-baseline section module digests, the nine dependency revisions and the toolchain, runs the default Lake build, and imports every module into a single environment to check axiom dependencies. The 609 C17 modules were independently compiled from source into a fresh object directory. The five modules on the direct MAIN window and Appendix D packing were compiled against those objects with warnings treated as errors. The 29 Section 8 modules were compiled from source into a new object directory, using previously replayed dependencies whose 245 source digests were rechecked. They produced 125 named axiom reports. The verifier also instantiates the native precision formula at every active center of the uncloned root. The combined audit inspected 12,664 project declarations, including 8,370 theorem declarations, and found zero local axioms. Its transitive axiom set consisted of `propext`, `Classical.choice`, and `Quot.sound`. The recorded compilation used the Lean compiler directly; the repository provides Lake as a reproduction entry point. For the other checked declarations in the theorem index, follow the [replay instructions](../shared/closeout/README.md) for their proof files.

[Named axiom output](verification/axioms.txt) · [Module hashes](verification/modules.sha256) · [Dependency pins](verification/dependency-pins.json) · [C17 compilation results](verification/c17-replay.json) · [Section 8 compilation results](verification/section8-replay.json) · [Uncloned register precision](verification/UnclonedPrecision.lean)

The project owner supplied the research direction and the earlier model. AI systems contributed to the mathematical proofs, formalization and review. This is a public research draft.

[Proof coverage and replay record](supplements/P5_CLOSEOUT_CROSSWALK_zh.md) · [AI disclosure](../AI_DISCLOSURE.md)
