# Chronological packet provider for the original §30.14 replay

This source bundle supplies the complete non-base import closure of
CanonicalPacketFullClock, the provider for the selected measured-core
counting proof. Module paths in sources/ are their exact Lean import
paths. No manuscript, draft, auxiliary route, or coverage claim is packaged.
Provider source is reproduced byte-for-byte; names are preserved for Lean
imports. The companion original-scope proof contains the four new
independently rebuilt proof modules and their claim map.

All 108 provider sources have checked provenance: 96 against a prior strict
source/object pair and 12 against a prior strict source/log SHA manifest.
The provider object audit independently loads the entire closure and checks
all 1,924 source-owned constants (1,160 theorems), with only the three
standard Lean axioms. These receipts do not claim a new cold 108-module
rebuild.

To rebuild, supply the exact CP131 baseline and Mathlib/package object
roots used to build it, then run this in a fresh output directory:

    python replay_providers.py --lean <lean-4.24.0-executable> --lean-path <CP131-object-root> --lean-path <Mathlib-object-root> --output <provider-build>

Pass additional --lean-path arguments for pinned library package roots.
Then add provider-build/objects to the paths of the companion
original-scope replay. PROVIDER_MANIFEST.json records imports and digests.
