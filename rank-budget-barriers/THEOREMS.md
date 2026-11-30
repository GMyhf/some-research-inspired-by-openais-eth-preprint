# Theorem index

The entries link to checked declarations and their hypotheses. The [kernel-check index](verification/declarations.tsv) lists the 3,043 named checks in the main build. The [proof coverage and replay record](supplements/P5_CLOSEOUT_CROSSWALK_zh.md) maps the manuscript to the formal statements and records the checks across the proof files.

## §2, scaled Hermite and independent errors

- [Paper5.HermiteGeneric.reconstruction_H1](formal/P5HermiteTransportGenericH1.lean)
- [Paper5.HermiteGeneric.original_compression_H2](formal/P5HermiteTransportGenericFinal.lean)
- [Paper5.HermiteGeneric.original_compression_H3](formal/P5HermiteTransportGenericFinal.lean)

## §2, whole factors, finite sums, off-grid ranks

- [Paper5.HermiteWholeFactor.original_whole_factor_rank](formal/P5HermiteWholeFactorBudget.lean)
- [Paper5.HermiteWholeFactor.original_whole_factor_sum_rank](formal/P5HermiteWholeFactorSum.lean)
- [Paper5.HermiteOffGrid.actual_transfer_rank_le](formal/P5HermiteOffGridRankUpper.lean)
- [Paper5.HermiteOffGrid.actual_off_grid_transfer_rank](formal/P5HermiteOffGridRankFinal.lean)

## §2–3, Smith, Hasse and observation lattices

- [P5H4.irreducible_square_profile](formal/P5H4IrredTransport.lean)
- [Paper5.CommonJets.a10_common_precision_exact_profile](formal/P5A11SharpCommonFinal.lean)
- [Paper5.a10_full](formal/P5A10Full.lean)
- [Paper5.a11_full](formal/P5A11Full.lean)

## §3, scalar readouts

- [Paper5.GenericReadout.exact_intrinsic_readout_capacity](formal/P5GenericReadoutIntrinsic.lean)
- [Paper5.GenericReadout.cut_readout_rank](formal/P5GenericReadoutCut.lean)
- [Paper5.GenericReadout.ordinary_interpolate](formal/P5GenericReadoutUni.lean)
- [Paper5.GenericReadout.ordinary_interpolate_rectangle](formal/P5GenericReadoutGrid.lean)
- [P5A2.one_pairing_hankel](formal/P5A2One.lean#L15-L24) and [P5A2.one_pairing_rank](formal/P5A2One.lean#L46-L65)
- [P5A2.twoEquiv](formal/P5A2Simultaneous.lean), [P5A2.simultaneous_basis_is_monomial](formal/P5A2SimulRank.lean#L39-L48) and [P5A2.simultaneous_coordinate_rank](formal/P5A2SimulRank.lean#L51-L68)

## §4.5, both MAIN providers, one input family

- [Paper5.AlwaysSatOriginal.Physical.uniform_main_and_sparse](formal/P5AlwaysSatOriginalPhysicalMAIN.lean)
- [Paper5.AlwaysSatOriginal.Physical.d_receives_original_M7](formal/P5AlwaysSatOriginalPhysicalDEntry.lean)
- [Paper5.AlwaysSatOriginal.Physical.Taylor.finite_direct_M5_M6](formal/P5AlwaysSatOriginalTaylorFinite.lean)
- [Paper5.AlwaysSatOriginal.Physical.Taylor.finite_sparse_M5_M6](formal/P5AlwaysSatOriginalTaylorFiniteSparse.lean)
- [Paper5.AlwaysSatOriginal.Physical.Taylor.actual_M7_MAIN_M6_uniform](formal/P5AlwaysSatOriginalTaylorProvider.lean)

## §4.5, the literal direct window

- [Paper5.AlwaysSatOriginal.Physical.Taylor.audit_printedWitness_mono](formal/P5DirectSourceWindow.lean)
- [Paper5.AlwaysSatOriginal.Physical.Taylor.audit_direct_source_window](formal/P5DirectSourceWindow.lean)

## §5, weighted common matching and charged representation

- [Paper5.HybridMulti.x1_arbitrary_layouts](formal/P5HybridMultiReal.lean)
- [HybridFrontier.routed_capacity](formal/HybridFrontier.lean)
- [HybridFrontier.realized_kraft](formal/HybridFrontier.lean)
- [HybridFrontier.covered_batches](formal/HybridFrontier.lean)

## §6, attainable measurements and the three iterators

- [P5MainIterator.finite_FA1](formal/P5MainIteratorSource.lean)
- [P5MainIterator.finite_FA3](formal/P5MainIteratorDense.lean)
- [P5MainIterator.eventual_FA4](formal/P5MainIteratorAsymptotic.lean)

## §7, native decoder and optimal retained windows

- [Paper5.P3.printed_root_p1](formal/P5P3NativeCriterion.lean)
- [Paper5.PrecisionOpt.all_native_real_bounds](formal/P5PrecisionOptFullTheta.lean)
- [Paper5.PrecisionOpt.all_native_isTheta_source_regime](formal/P5PrecisionOptFullTheta.lean)

## §8, one MAIN and one D layout

- [Paper5.HybridClosure.actual_joint_tied_layouts](formal/P5HybridClosureActual.lean)
- [Paper5.HybridClosure.twoMethodScan_exact](formal/P5HybridClosureScan.lean)
- [Paper5.HybridClosure.Printed.checked_actual_printed_E1](formal/P5HybridClosurePrintedEnd.lean)

## §8, two coordinates of one method

- [Two prescribed MAIN nodes on one placement](formal/P5HybridMainOnlyPrinted.lean) and [the group-product identity and scan fee](formal/P5HybridMainOnlyTerminal.lean)
- [Two prescribed retained coordinates of one cloned D packing, with active centers, native precision and exact count](formal/P5HybridDOnlyPrinted.lean)
- [Levels 0 and 1 of one uncloned D packing, the original model count and root contraction](formal/P5HybridDUnclonedSource.lean)
- [Eventual uncloned size guards](formal/P5HybridDUnclonedParams.lean), [tensor-file count](formal/P5HybridDUnclonedCount.lean) and [uncloned bucket-scan fee](formal/P5HybridDUnclonedScan.lean)
- [Native register precision at every active uncloned root center](verification/UnclonedPrecision.lean) and [its named axiom output](verification/UnclonedPrecision.txt)

## §10, quadratic hashes

- [Paper5.FrontendG1.quadratic_walsh_divisible](formal/P5FrontendG1Quadratic.lean)
- [Paper5.FrontendG1.polynomial_hash_rank_divisible](formal/P5FrontendG1Polynomial.lean)

## §11, native selection and padding

- [Paper5.RootGreedy.every_prefix_nonincreasing](formal/P5RootGreedyCollision.lean)
- [Paper5.RootGreedy.every_full_transcript_collision](formal/P5RootGreedyCollision.lean)
- [Paper5.RootGreedy.minimizing_transcript_exists](formal/P5GreedyExistence.lean)
- [Paper5.D1Literal.sourceTrace_collision](formal/P5EveryPrintedRoot.lean)
- [Paper5.D1Literal.source_packing_exists](formal/P5EveryPrintedRoot.lean)

## §11, every collision packing and every pin input

- [Paper5.D1Literal.every_packing_pin_domination](formal/P5EveryCollisionPacking.lean)
- [Paper5.D1Literal.every_collision_packing_visits](formal/P5EveryCollisionPacking.lean)
- [Paper5.D1Literal.eventual_every_printed_root](formal/P5EveryPrintedRoot.lean)
- [Paper5.D1Literal.eventual_every_collision_packing_root](supplements/P5OverlayEventualCollision.lean)
- [Paper5.D1Literal.eventual_collision_root_same_agenda_count_and_visits](supplements/P5OverlayD1ValueAndVisits.lean)
- [Paper5.D1Literal.oldRow_dispatch_selects_clause_network](supplements/P5D1PrintedDispatcher.lean)
