# Exact Computation at Finite Precision: Algebraic Interfaces and Resource Bounds

**Chuhang Ding · Peking University**

- [Paper (PDF)](Exact_Computation_at_Finite_Precision.pdf) · [LaTeX](Exact_Computation_at_Finite_Precision.tex)
- [Frozen CP131 Lean sources](formal/) · [Dependency information](formal/REPLAY.md)
- [Lean declarations and replay evidence by section](verification/claims/README.md)
- [Claim-to-Lean map](verification/theorem-map.tsv) · [Verification scope](verification/SCOPE.md) · [Clean build and axiom evidence](verification/windows/final/strict_audit_receipt.json) · [File hashes](SHA256SUMS.txt)

The clean build recompiled all 8,878 project modules from source. The all-declaration audit covers 188,876 owned declaration records, including private and generated declarations, and reports only `propext`, `Classical.choice`, and `Quot.sound`. A successful build and axiom audit do not, by themselves, establish correspondence with every prose claim; see the map for individual status and the scope notes for external results.

**AI assistance.** Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.

The §30.14 Lean endpoint checks exact counting for the chronological literal numbering, via the actual child or complete probe and the Lucas decoder. Its same-run clock uses direct enumeration and includes a factor `2^E + 1`, where `E` is the query graph's edge count. It does not certify the original fast recursive clock for this exact query.
