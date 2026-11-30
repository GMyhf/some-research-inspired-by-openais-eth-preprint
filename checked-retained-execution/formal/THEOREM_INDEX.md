# Paper 6 endpoint declarations

These are the complete named checks in the official endpoint audits. The per-module probes are listed in the source manifest.

The [current C1 and J8 statements](CURRENT_THEOREMS.md) are part of the Main source plan; the R119 endpoints listed below retain their original scope.

## Main

[J2R119ProbabilityBridge](sources/main/J2R119ProbabilityBridge.lean)

- `J2R119Probability.ExpectedGuarantee`
- `J2R119Probability.words_expected`
- `J2R119Probability.complete_words_expected`
- `J2R119Probability.words_expected_sup`

[J2R119ProbabilityPublished](sources/main/J2R119ProbabilityPublished.lean)

- `J2R119Probability.GroupedProbabilityGuarantee`
- `J2R119Probability.CompleteOnlyProbabilityGuarantee`
- `J2R119Probability.actual_grouped_probability`
- `J2R119Probability.actual_complete_only_probability`
- `J2R119Probability.actual_J2_published_expected_probability`

[J6R111FreshStartupBinding](sources/shared/J6R111FreshStartupBinding.lean)

- `J6R111FreshStartupBinding.literal_chosen_startup_uses_original_closed_input_rate`

[J6R116FreshPhysicalRetained](sources/shared/J6R116FreshPhysicalRetained.lean)

- `J6R114PrescribedReceipts.fresh_physical_execution_counts_the_original_CNF_and_pays_actual_startup`
- `J6R114PrescribedReceipts.freshPhysicalPlanFromHeldSource`
- `J6R114PrescribedReceipts.fresh_posted_and_mounted_payload_has_literal_source_scale`

[J6R116ReadyFromHeld](sources/shared/J6R116ReadyFromHeld.lean)

- `J6R116ReadyFromHeld.actual_held_retained_payload_has_source_scale`

[J6R116ReadyFromHeldMeter](sources/shared/J6R116ReadyFromHeldMeter.lean)

- `J6R116ReadyFromHeld.the_actual_preparer_returns_source_scale`

[J6R116RetainedExteriorPeakChart](sources/shared/J6R116RetainedExteriorPeakChart.lean)

- `J6R116RetainedExteriorPeak.actual_paid_chart_and_retained_exterior_path_take_one_named_maximum`

[J6R117HeldPhysicalImage](sources/shared/J6R117HeldPhysicalImage.lean)

- `J6R117HeldPhysicalImage.useTheActualHeldConfiguration`

[J6R117RetainedExteriorClockFinish](sources/shared/J6R117RetainedExteriorClockFinish.lean)

- `J6R117RetainedExteriorClock.actual_prescribed_exterior_clock_with_real_first_and_retained_subtrees`

[J6R118FinalRawMeasuredClock](sources/shared/J6R118FinalRawMeasuredClock.lean)

- `J6R114PrescribedReceipts.original_ready_fresh_run_counts_and_pays_the_source_clock`

[J6R118ReadyRootClockImage](sources/shared/J6R118ReadyRootClockImage.lean)

- `J6R118ReadyRootClock.actual_posted_ready_root_has_its_source_seed`

[J6R52FreshShapePaidSetup](sources/shared/J6R52FreshShapePaidSetup.lean)

- `J6R52FreshShape.generated_fresh_root_uses_literal_source_cutoff`
- `J6R52FreshShape.generated_fresh_odd_precision`

[Paper6R119LiteralSourceRun](sources/shared/Paper6R119LiteralSourceRun.lean)

- `J6R114PrescribedReceipts.runAtLiteralSourcePrecision`
- `J6R114PrescribedReceipts.literal_source_startup_emits_the_padded_source_ordinal`
- `J6R114PrescribedReceipts.literal_source_run_counts_and_pays_the_same_clock`

[Paper6R119PhysicalSpace](sources/shared/Paper6R119PhysicalSpace.lean)

- `J6R114PrescribedReceipts.posted_row_workspace_uses_source_size`

[Paper6SourceSize](sources/shared/Paper6SourceSize.lean)

- `Paper6SourceSize.sourceNativeSize`
- `Paper6SourceSize.sourceNativeSize_le_wires`
- `Paper6SourceSize.sourcePaddedSize`
- `Paper6SourceSize.padded_size_eq`
- `Paper6SourceSize.sourceInitialPrecision`
- `Paper6SourceSize.sourceInitialPrecision_eq`
- `Paper6SourceSize.sourceInitialPrecision_pos`
- `Paper6SourceSize.sourceInitialPrecision_le_sq`
- `Paper6SourceSize.sourcePaddedSize_ceiling`
- `Paper6SourceSize.subdivision_clog_eq`

## Binary

[CanonicalChosenInstance](sources/binary/CanonicalChosenInstance.lean)

- `Paper6CanonicalChosenInstance.actual_chosen_order_is_the_metered_prefix`
- `Paper6CanonicalChosenInstance.the_paid_table_matches_every_actual_chosen_prefix`

[CanonicalFreshPhysicalCount](sources/binary/CanonicalFreshPhysicalCount.lean)

- `J6R114PrescribedReceipts.runFreshBinaryOrderCount`
- `J6R114PrescribedReceipts.binary_order_actual_run_counts_the_original_CNF`
- `J6R114PrescribedReceipts.freshBinaryExactRows`
- `J6R114PrescribedReceipts.binary_order_at_literal_source_precision_counts`

[CanonicalFreshPhysicalTime](sources/binary/CanonicalFreshPhysicalTime.lean)

- `J6R114PrescribedReceipts.binary_order_ready_fresh_count_and_time`
- `J6R114PrescribedReceipts.binary_order_at_literal_source_precision_counts_and_time`

[J6R111FreshStartupBinding](sources/shared/J6R111FreshStartupBinding.lean)

- `J6R111FreshStartupBinding.literal_chosen_startup_uses_original_closed_input_rate`

[J6R116FreshPhysicalRetained](sources/shared/J6R116FreshPhysicalRetained.lean)

- `J6R114PrescribedReceipts.fresh_physical_execution_counts_the_original_CNF_and_pays_actual_startup`
- `J6R114PrescribedReceipts.freshPhysicalPlanFromHeldSource`
- `J6R114PrescribedReceipts.fresh_posted_and_mounted_payload_has_literal_source_scale`

[J6R116ReadyFromHeld](sources/shared/J6R116ReadyFromHeld.lean)

- `J6R116ReadyFromHeld.actual_held_retained_payload_has_source_scale`

[J6R116ReadyFromHeldMeter](sources/shared/J6R116ReadyFromHeldMeter.lean)

- `J6R116ReadyFromHeld.the_actual_preparer_returns_source_scale`

[J6R116RetainedExteriorPeakChart](sources/shared/J6R116RetainedExteriorPeakChart.lean)

- `J6R116RetainedExteriorPeak.actual_paid_chart_and_retained_exterior_path_take_one_named_maximum`

[J6R117HeldPhysicalImage](sources/shared/J6R117HeldPhysicalImage.lean)

- `J6R117HeldPhysicalImage.useTheActualHeldConfiguration`

[J6R117RetainedExteriorClockFinish](sources/shared/J6R117RetainedExteriorClockFinish.lean)

- `J6R117RetainedExteriorClock.actual_prescribed_exterior_clock_with_real_first_and_retained_subtrees`

[J6R118FinalRawMeasuredClock](sources/shared/J6R118FinalRawMeasuredClock.lean)

- `J6R114PrescribedReceipts.original_ready_fresh_run_counts_and_pays_the_source_clock`

[J6R118ReadyRootClockImage](sources/shared/J6R118ReadyRootClockImage.lean)

- `J6R118ReadyRootClock.actual_posted_ready_root_has_its_source_seed`

[J6R52FreshShapePaidSetup](sources/shared/J6R52FreshShapePaidSetup.lean)

- `J6R52FreshShape.generated_fresh_root_uses_literal_source_cutoff`
- `J6R52FreshShape.generated_fresh_odd_precision`

[Paper6R119LiteralSourceRun](sources/shared/Paper6R119LiteralSourceRun.lean)

- `J6R114PrescribedReceipts.runAtLiteralSourcePrecision`
- `J6R114PrescribedReceipts.literal_source_startup_emits_the_padded_source_ordinal`
- `J6R114PrescribedReceipts.literal_source_run_counts_and_pays_the_same_clock`

[Paper6R119PhysicalSpace](sources/shared/Paper6R119PhysicalSpace.lean)

- `J6R114PrescribedReceipts.posted_row_workspace_uses_source_size`

[Paper6SourceSize](sources/shared/Paper6SourceSize.lean)

- `Paper6SourceSize.sourceNativeSize`
- `Paper6SourceSize.sourceNativeSize_le_wires`
- `Paper6SourceSize.sourcePaddedSize`
- `Paper6SourceSize.padded_size_eq`
- `Paper6SourceSize.sourceInitialPrecision`
- `Paper6SourceSize.sourceInitialPrecision_eq`
- `Paper6SourceSize.sourceInitialPrecision_pos`
- `Paper6SourceSize.sourceInitialPrecision_le_sq`
- `Paper6SourceSize.sourcePaddedSize_ceiling`
- `Paper6SourceSize.subdivision_clog_eq`
