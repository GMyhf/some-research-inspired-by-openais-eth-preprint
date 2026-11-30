# Reproduce the targeted replay in the pinned local workspace

This package contains the exact four source targets, their original strict
logs and receipts, independently generated audit logs, and additional
stage proof sources. It does not contain every source and object in the
inherited Paper VII/Mathlib/local workspace.

The supplied replay script uses the original workspace layout and exact
locked Lean compiler. In that workspace, put Replay-Final-Canonical.ps1
at verification/T2CanonicalFreshReplay/Replay.ps1 and
prepare-lean-exact-local-cache.ps1 at general/prepare-lean-exact-local-cache.ps1.
Use a new run name (the example deliberately omits the resume switch). From the root:

    & ./verification/T2CanonicalFreshReplay/Replay.ps1 `
        -OuterSeal outer/T2OuterDispatchSolvedEnvelopeReplay04 `
        -HighSeal general/t2-right-high-kernel-01 `
        -AdapterSeal verification/general-sender-bridge/T2DenseSyntaxTannerAdapterReplay02 `
        -FinalSeal general/t2-fully-native-both-replay-01 `
        -Run fresh-05

The script checks the exact source and prior receipt association, removes
prior target objects from the active loader, recompiles the four sources
topologically with warnings promoted to errors, independently checks their
named axioms, and compares fresh source and audit-log digests. Its use of
already validated lower-layer objects is intentional. Fresh object hashes
can differ due to the build location. Validation of the canonical
source/count theorem is separate from OpenAI's Comparator interface.

The included replay resumed from two source-rebuilt modules in fresh-03 after a helper changed the script's working directory. The resumed run validated those exact object hashes and standard-axiom logs, then rebuilt the remaining adapter and top-level theorem. The default replay omits this resume optimization.