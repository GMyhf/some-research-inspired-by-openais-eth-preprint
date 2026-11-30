# Strict replay of Papers 2 and 3

The command in each paper's README was run from that paper's directory. The Paper 2 run rebuilt all 124 project modules in a fresh project build directory using cached dependencies at the recorded revisions. The ordinary default Lake build then succeeded. The Paper 3 run reused those project outputs and repeated the declaration and axiom audits.

The two runs agreed on the source hashes, dependency revisions, set of theorem names and axiom reports. The adjacent files contain the first run's build and audit output. The [older verification record](../result.txt) covers the 106 shared modules.

The warning cleanup touched 17 proof files. An independent comparison against the parent edition found identical Lean kernel types for all 1,427 public theorems, including their binders. The SHA-256 of the sorted declaration-to-type-hash JSON was `042b917da0e1b1b5d361449ecf2f63ccdbf9dd9920d6caa3007e66c4691ef6e9` for both editions.
