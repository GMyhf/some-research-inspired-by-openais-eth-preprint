# Exact Computation at Finite Precision: Algebraic Interfaces and Resource Bounds

**Chuhang Ding · Peking University**

- [Paper (PDF)](Exact_Computation_at_Finite_Precision.pdf) · [LaTeX](Exact_Computation_at_Finite_Precision.tex)
- [Lean project and all current proof modules](formal/) · [Dependency information](formal/REPLAY.md)
- [Archived section-by-section verification](verification/claims/README.md)
- [Claim-to-Lean map](verification/theorem-map.tsv) · [Verification scope](verification/SCOPE.md) · [Clean build and axiom evidence](verification/windows/final/strict_audit_receipt.json) · [File hashes](SHA256SUMS.txt)

The clean build of the frozen baseline recompiled 8,878 project modules from source. Its all-declaration audit covers 188,876 owned declaration rows, including 113,273 Lean theorem declarations, and reports only `propext`, `Classical.choice`, and `Quot.sound`. These counts are for that baseline. The integrated proof modules outside it are reported in the claim-specific replay records linked above. A successful build and axiom audit do not, by themselves, establish correspondence with every prose claim; see the map for individual status and the scope notes for external results.

**AI assistance.** Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.

Section 30.14 gives an ordinary machine that reads the signed CNF and writes its exact model count. For each fixed configuration it uses clause-occurrence order, reconstructs the full child or probe word, and runs the Lucas decoder within the degree-sensitive recursive time bound and polynomial workspace. A second machine returns the full word at the same bound. [Count theorem](formal/HistogramNativeCompose.lean) · [Word theorem](formal/HistogramPacketEndpoint.lean) · [Replay evidence](verification/claims/30-14-chronological-execution/README.md) · [Verification scope](verification/SCOPE.md)
