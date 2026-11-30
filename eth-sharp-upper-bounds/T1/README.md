# ETH sharp upper bounds: fixed-density milestone (T1 only)

The ordinary CP74 endpoint SharpETH.Fixed.ConcreteNative.sharp_fixed_density
chooses one machine per fixed clause width, before the formula and density.
From an actual normalized CP74 CNF word it produces the whole exact count
and bounds time and all-prefix visited space on the same run, with no prepared
layout or table input. These results do not assert the general-density T2
endpoint, an official OpenAI T3 replay, or an original-algorithm lower bound.

This source/evidence capsule has the frozen extension modules and both clean
A/B receipts and logs. It is not a standalone distribution of Lean or
Mathlib and contains no historical project object files. The two replays
started with empty extension object roots and reused independently audited,
hash-pinned CP74 and mathlib objects. A cold rebuild of CP74 was not done here.

Base source: Paper_VII_Continuation_Checkpoint_2026-11-28_74.zip.
SHA-256 994f0f2b4e825d31d8c1186485c0194a3bb0727efe523ab123e3e3f3a7677289.
Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b).
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
Source topology and exact direct baseline digests are in the frozen manifest.
The recorded Windows replay driver uses locally prepared audited baseline
roots: adapt the roots and regenerate the manifest after restoring those
pins on another host; do not bypass their file-hash checks. No PR submitted.
