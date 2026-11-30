# Chronological ordinary-machine execution (§30.14)

## Exact endpoints

- `Paper7.DiagonalCompose.HistogramNativeCompose.compact_chronological_count`: for each fixed `rank, p, H, dt, full`, one ordinary decider takes the actual signed input bytes and returns the original count, encoded in exactly `q.n+1` bits. The witness provides the same execution's actual elapsed steps and polynomial scratch bound, with time bounded by a polynomial times `Rate.gain K (max 1 h.g.E) (ChronologyFastHeader.positiveDegree h)` on the compact original chronological graph.
- `Paper7.DiagonalCompose.HistogramNativeCompose.compact_chronological_packet`: the analogous fixed ordinary machine returns all bits of the high-precision child or complete-probe word for the clone numbered in input clause order (`ChronologicalConcrete.concrete q`). This is a separate endpoint, not a claim that the count-return endpoint exposes two output files.

The proof does not assert that the old direct-enumeration implementation has the faster clock. It uses the native recursive evaluator with the same physical chronological incidences, a counted low-width histogram jet, an actual callback, and a charged high-word reconstruction. No a priori low-precision table or preprocessing oracle is available to the machine. Neither theorem claims a SAT bound in another model or a result for arbitrary source layouts outside the chronological model.

## Coverage

`ChronologyFastHeader`, `HistogramFastHeaderCore`, `HistogramFastHeader` establish the physical addressing, source file and measured scheduler. `HistogramEntryFile`, `HistogramDispatch`, `HistogramActualDispatch` build the actual row-producing callback and its cost-valid native dispatch. `HistogramRowSemantics` uses the original `OrderedSemantics.CanonicalLists` row orders to identify the whole emitted low jet, not merely its individual mathematical coefficients. `HistogramDigits`, `HistogramSemiring`, `HistogramSlice`, `HistogramPostprocessor`, and `HistogramPostPublic` give exact physical recovery and high-word algebra at finite precision. `HistogramFastCompose`, `HistogramNativeCompose`, and `HistogramPacketEndpoint` provide the same-run resource composition and the two final endpoints.

## Build and audit

From paper-vii/formal, with the pinned Lean 4.24.0 and Mathlib configuration:

    lake build +HistogramPacketEndpoint
    lake env lean -DwarningAsError=true ../verification/claims/30-14-chronological-execution/FocusedAudit.lean

The 15 modules in the receipt were strictly recompiled against the frozen dependencies. The included audit covers all 193 owned declarations (123 theorems), with only propext, Classical.choice, and Quot.sound. This is a targeted replay, not a second clean rebuild of the entire paper.
