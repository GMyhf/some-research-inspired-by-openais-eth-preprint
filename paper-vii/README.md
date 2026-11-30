# Paper VII — Finite precision, algebraic interfaces, and exact computation

**Chuhang Ding · Peking University**

- [Paper (PDF)](Paper_VII.pdf) · [LaTeX](Paper_VII.tex)
- [Frozen CP131 Lean sources](formal/) · [Dependency information](formal/REPLAY.md)
- [Lean declarations and replay evidence by section](verification/claims/README.md)
- [Claim-to-Lean map](verification/theorem-map.tsv) · [Verification scope](verification/SCOPE.md) · [Clean build and axiom evidence](verification/windows/final/strict_audit_receipt.json) · [File hashes](SHA256SUMS.txt)

The clean build recompiled all 8,878 project modules from source. The all-declaration audit covers 188,876 owned declaration records, including private and generated declarations, and reports only `propext`, `Classical.choice`, and `Quot.sound`. A successful build and axiom audit do not, by themselves, establish correspondence with every prose claim; see the map for individual status and the scope notes for external results.

**AI assistance.** Chuhang Ding set the research questions and direction and proposed conjectures. AI assistants and agents contributed to proofs, tests, Lean formalization, review, and writing.
