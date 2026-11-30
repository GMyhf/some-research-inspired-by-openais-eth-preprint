# §30.14: physical return and exact count

This directory checks the original measured-core construction with a legal local chart fixed throughout. It uses the actual diagonal child or complete probe at the prescribed width, not an abstract value estimate. The ordinary count theorem composes a fixed chronological implementation with the Lucas reader in the same timed execution.

| Original-scope claim | Lean declaration in Paper7.CP131CarrierOrder.SectionQuantifier |
|---|---|
| Parsimonious occurrence cloning on the chosen core | chosen_models |
| Actual child return decodes to the original model count | count_child_on_chosen_core |
| Actual complete probe decodes to the original model count | count_full_on_chosen_core |
| The retained word at working precision preserves signed soft information | chosen_residue_iff_integer, chosen_physical_word_iff_integer |
| Original core literal numbering is the preceding-clause prefix count plus slot | core_ordinal |
| A fixed ordinary program computes the count from the raw signed file with explicit same-run time and space | prose_scope_count |

The fixed-machine assertion is for each fixed rank, precision tuple, and mode. Both return modes use the corresponding actual selected core.

## Reproduce

Use the Lean 4.24.0 / Mathlib environment in the replay receipt. Build the exact CP131 base dependencies and the verified chronological packet dependency containing CanonicalPacketFullClock. Include their object roots in the Lean path. Run this script with an unoccupied output directory, one --lean-path argument for each required root, and optionally the CP131 baseline manifest for provenance:

    python replay.py --lean <lean-4.24.0-executable> --lean-path <CP131-object-root> --lean-path <chronological-packet-object-root> --lean-path <Mathlib-object-root> --output <fresh-build>

Also include any pinned dependency package paths required by these objects (for example Batteries and Aesop). The exact direct dependency object digests are in verification/REPLAY_RECEIPT.json. The script recompiles the four source modules and audits every owned constant, including generated and private declarations. It treats all warnings as errors.

This clean replay does not recompile previously pinned external or CP131 dependencies.

The §30.14 Lean endpoint checks exact counting for the chronological literal numbering, via the actual child or complete probe and the Lucas decoder. Its same-run clock uses direct enumeration and includes a factor `2^E + 1`, where `E` is the query graph's edge count. It does not certify the original fast recursive clock for this exact query.
