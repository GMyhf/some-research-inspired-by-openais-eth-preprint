# Exact Computation at Finite Precision: Algebraic Interfaces and Resource Bounds

**Chuhang Ding · Peking University**

- [Paper (PDF)](Exact_Computation_at_Finite_Precision.pdf) · [LaTeX](Exact_Computation_at_Finite_Precision.tex)
- [Frozen CP131 Lean sources](formal/) · [Dependency information](formal/REPLAY.md)
- [Lean declarations and replay evidence by section](verification/claims/README.md)
- [Claim-to-Lean map](verification/theorem-map.tsv) · [Verification scope](verification/SCOPE.md) · [Clean build and axiom evidence](verification/windows/final/strict_audit_receipt.json) · [File hashes](SHA256SUMS.txt)

The clean build recompiled all 8,878 project modules from source. The all-declaration audit covers 188,876 owned declaration records, including private and generated declarations, and reports only `propext`, `Classical.choice`, and `Quot.sound`. A successful build and axiom audit do not, by themselves, establish correspondence with every prose claim; see the map for individual status and the scope notes for external results.

**AI assistance.** Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.

The [compact chronological execution](verification/claims/30-14-chronological-execution/README.md) proves the tight degree-sensitive clock from the raw signed CNF, for either the exact count or the complete original packet word. The separate §30.14 direct execution writes the exact count from the signed CNF via the actual child or complete probe and the Lucas decoder. Its same-run Direct clock includes a factor `2^E + 1`, where `E` is the compact query graph’s edge count. The conditional original fast recursive clock has separate hypotheses on the query, the native return and its costs. See the [verification scope](verification/SCOPE.md).
