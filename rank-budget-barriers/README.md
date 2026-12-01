# Rank-Budget Barriers for Interpolation Algorithms

The paper studies how much rank a prescribed interpolation procedure can recover from local data. It proves bounds for nonuniform Hermite jets, attainable Boolean measurements, affine combinations across layouts and the literal root loop of the printed Appendix D evaluator.

[Paper (PDF)](paper/rank_budget_barriers.pdf) · [LaTeX source](paper/rank_budget_barriers.tex) · [Theorem index](THEOREMS.md) · [Full declaration and axiom audit](verification/full-declaration-audit/README.md)

## Results and scope

Sections 11 and 18 give the literal root-visit bound for **every** physical packing satisfying the source collision inequality and **every** pin input to that same packing, under the stated graph and parameter hypotheses. It also proves that the printed conditional-expectation method satisfies the inequality for any minimizing tie rule. The [same-agenda theorem](formal/P5OverlayD1ValueAndVisits.lean) joins the lower bound and correct count residue on that root. Section 18.1 carries the same direct MAIN rank witness from the window for the input-degree bound $3n-2$, computed from the actual factor scopes, to the window for the source cap $3n$.

Section 8 proves the cross-method product and the two-MAIN and two-D products on a single layout of the respective method. On the original uncloned D input the two groups use active levels 0 and 1 of the same root. For every pin assignment their product is the natural-number model count. The local operands are the arbitrary group functions allowed in Section 8. The linear scan fee covers evaluation of the prepared group operands. Obtaining those operands from particular original jets or child contractions is outside this result. The high-order sparse MAIN rank argument uses the proved terminal parity. The source fixed-density bit-time upper bound and the existence of expander families are cited external results. The lower bound counts visits of the literal evaluator.

## Reproduction

Install the Lean toolchain specified in [formal/lean-toolchain](formal/lean-toolchain). With Python 3, Git and Lake available, run the following commands from this paper's directory.

```sh
cd formal
lake exe cache get
cd ..
python verify.py --logs ./replay
```

The verifier checks both source manifests, the nine dependency pins and the Lean toolchain, runs the Lake build, and audits every stored declaration of the exact union of the 674 project modules. The recorded audit has **13,343 declaration rows and 8,911 theorem rows**, with no project axioms or `sorryAx`. The output includes private and generated kernel declarations and counts each stored (module, name) separately. Omit `--logs` to run without keeping the audit files. The separate check of all active uncloned-root precisions is retained.

The current receipt rebuilds 31 modules from source with warnings treated as errors, reuses 643 reviewed project objects and runs a new audit across their union. The [earlier 643-module audit](verification/joint-kernel.txt) and named checks remain available as historical evidence, not the current totals. For other declarations indexed outside this Lake project, see the [replay instructions](../shared/closeout/README.md).

[Named axiom output](verification/axioms.txt) · [Baseline source hashes](verification/modules.sha256) · [Current-section source hashes](verification/current-section-modules.sha256) · [Dependency pins](verification/dependency-pins.json) · [C17 compilation results](verification/c17-replay.json) · [Section 8 compilation results](verification/section8-replay.json) · [Uncloned register precision](verification/UnclonedPrecision.lean)

The project owner supplied the research direction and the earlier model. AI systems contributed to the mathematical proofs, formalization and review. This is a public research draft.

[Proof coverage and replay record](supplements/P5_CLOSEOUT_CROSSWALK_zh.md) · [AI disclosure](../AI_DISCLOSURE.md)
