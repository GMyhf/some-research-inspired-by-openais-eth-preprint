# Comparator crosswalk and charged execution transport

The theorem `SharpETH.Crosswalk.Full.sharp_on_primitive` is the endpoint of the
Lean 4.24.0 compatibility replay. It compiles the actual independently proved
T1/T2 file routine into a single finite primitive controller at each fixed CNF
width. Both density branches use that same controller. The theorem starts at
the official-format boolean input, writes the two exact physical output tapes,
uses the SAT answer as the terminal state, and bounds visited cells at every
prefix of the very same trace. The canonicality condition for raw files has been
proved internally on the official encoding; it is not an additional assumption
of this theorem.

This is a **one-way, charged realization**, not an isomorphism of the two
machines. The upstream comparator proof uses a different runtime rate. This
bundle neither modifies nor claims acceptance by the upstream comparator.

## What is proved

- `ComparatorInputBridge`, `ComparatorInputOrder`, and
  `ComparatorInputEndpoint`: exact formula equivalence, satisfying count and
  width preservation, exact encoded word, automatic canonicality, and both
  original density results on that word. In the reverse direction raw
  canonicality does not impose outer ordering; exact re-encoding additionally
  requires lexicographically sorted clause rows.
- `FileCallHalt`: a source routine with (h) tapes uses (6h+2) primitive
  steps per live synchronous step, plus at most (2h+1) for the terminal
  administrative dispatch. The physical pair of source output tracks is
  returned correctly at every integer coordinate.
- `InputSetup`, `OutputFinish`, and `CrosswalkFull`: initializes the
  occupancy track in (5|x|+2) steps, executes the source routine, then writes
  exact fresh count/answer tapes and halts in (5|y|+5) output steps. The
  separate component clocks are added on **one** trace.
- `CrosswalkResources` and `CrosswalkComparator`: converts a radius for the
  actual primitive prefixes into a visited-cell bound including the preloaded
  input; absorbs conversion overhead in the two polynomial factors without
  changing the sharp exponential terms.

## Replay (Lean 4.24.0 compatibility layer)

The recorded clean replay built all 26 listed modules. The full audit covered
1,215 stored declaration rows, including 763 theorem rows, with only
`propext`, `Classical.choice` and `Quot.sound`. See the
[build receipt](verification/receipt.json) and [audit output](verification/logs/CombinedAudit.log).

First run the [standalone rebuild](../../rebuild/README.md) and retain its
`obj` folder and pinned external library object directories. Then run:

```text
python replay.py --lean /path/to/lean --paper-build /path/to/.clean-project/obj \
  --external /path/to/mathlib/.lake/build/lib/lean --build /new/crosswalk-replay
```

Add one `--external` per remaining pinned package's object directory, for
example Batteries. The replay requires a nonexistent output directory, treats
warnings as errors, recompiles the crosswalk sources, and rejects extra
axioms. `CombinedAudit` audits stored declarations, not just the public
theorem. It deliberately reuses the checked standalone T1/T2 build and the
pinned third-party dependency objects.

The comparator configuration and declaration sources are pinned to
[openai/math 3344da5](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).
`ComparatorCNFSpec`, `ComparatorBinaryFixture24` and `CountWordFixture24`
retain the corresponding specification definitions. The primitive/located
fixtures adapt the pinned machine and monitoring interface to 4.24.0; the tape
fixtures preserve their accompanying Mathlib attribution. The upstream source
license is included. No challenge placeholder is used as proof evidence.

The source and evidence here are independent of upstream CI. Lean 4.24.0
objects do not load in Lean 4.34.1. The [separate field-level 4.34.1 replay](official-4341/REPLAY.md) does
verify seven upstream interface properties, but that does not constitute a
native 4.34.1 build of this full composed T1/T2 endpoint.
