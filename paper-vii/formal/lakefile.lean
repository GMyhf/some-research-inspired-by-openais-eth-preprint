import Lake
open Lake DSL

package «paper-seven» where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"

@[default_target]
lean_lib Legacy where
  srcDir := "Legacy"
  roots := #[
    `AlgebraicLifting, `ArbitraryDecoder, `BalancedUnion, `BangCore,
    `BooleanMeasurement, `BooleanSummation, `CaterpillarRange, `CertifiedBarrier,
    `CommonMatchingSelection, `DeterminingBranches, `DiagonalQueryTree, `DyadicEnvelope,
    `EmpiricalCutMoments, `EuclideanBudget, `ExpanderBarrier, `FermatQuotient,
    `FiniteAlgebraReadout, `FiniteGrowth, `FiniteMessage, `FiniteMoments,
    `FiniteSelection, `FixedSchedule, `FullGroupBarrier, `GeometricBudget,
    `GraphCutMoments, `GroupProducts, `GuardedBarrier, `HenselInverse,
    `HermiteJetTransport, `HuberCorrelation, `HuberEdgeCorrelation, `HuberPotential,
    `HybridFrontier, `IndependentThinning, `InnerProductDiagonal, `IntegerWeightCode,
    `IntegralOutputTransfer, `LocalVariance, `LogarithmicBudget, `MainClonedCNF,
    `MainIncidence, `MatchingCore, `MatchingThinning, `MenuBounds,
    `ModelEquivalence, `NativeBaseChange, `NativeEscape, `NativeJetEvaluation,
    `NativeMomentReconstruction, `NaturalSemantics, `NewtonCapacity, `NoAlgebraicSection,
    `NonlinearProgram, `NonunitBudget, `OverlappingRank, `PermissionZeta,
    `PhysicalAcquisition, `PinnedCNF, `PositiveSupport, `PowerCost,
    `PrecisionAlgebra, `PrecisionLattice, `PrecisionTransport, `PrimitiveDenominator,
    `ProductVariance, `RetunedLayout, `ScaledGridTransfer, `SeparatedRank,
    `ShiftedAcquisition, `SimultaneousOrientation, `SourceBarrier, `SourceCoordinates,
    `SourceDensity, `SquareZeroPacking, `ThinningBlockBounds, `TruncatedGeometric,
    `TruncatedProbeMenu, `WeightedHybrid
  ]

@[default_target]
lean_lib Paper7 where
  globs := #[.submodules `Paper7]

@[default_target]
lean_lib VerifiedClaims where
  roots := #[
    `ActualOldRowBits, `ActualOldRowLocator, `BackendScalar, `BareChronologyCertificate,
    `CP131.ActualCriticalPath, `CP131.ActualDivision, `CP131.ActualDivisionAudit, `CP131.ActualDivisionPhysical,
    `CP131.ActualDivisionPoles, `CP131.ActualDivisionTests, `CP131.ActualDivisionWrites, `CP131.AdaptiveCriticalPathExample,
    `CP131.DiagonalNativeBackend, `CP131.DiagonalPhysicalHeaders, `CP131.DiagonalProgramBounds, `CP131.DiagonalPublicProgram,
    `CP131.DiagonalRawHeaders, `CP131.DiagonalReplyClock, `CP131.DiagonalSourceMeasures, `CP131.DiagonalUniformHeader,
    `CP131.ForcedClosingArc, `CP131.GroundDialogueTrace, `CP131.N12Audit, `CP131.N12Guarded,
    `CP131.N12GuardedTests, `CP131.PhysicalWriteExamples, `CP131.PhysicalWrites, `CP131.PlanarEndpointExamples,
    `CP131.PlanarHamiltonianEndpoints, `CP131.PlanarOddEndpoint, `CP131.RawBudget, `CP131.RawBudgetEndpoint,
    `CP131.RawBudgetExamples, `CP131.RawBudgetFrame, `CP131.StageInterfaceCounterexample, `CanonicalPacketBound,
    `CanonicalPacketExactResidue, `CanonicalPacketFullClock, `CanonicalPacketReceiver, `CertificateBytes,
    `CertificateCurrentTape, `CertificateOffsets, `CertificateTapeLookup, `CertifiedCloneOrder,
    `CertifiedCycleRows, `CertifiedFiberExact, `CertifiedFiberResult, `CertifiedFiberTape,
    `ChronologicalActualDispatch, `ChronologicalActualProtocol, `ChronologicalCanonicalGeometry, `ChronologicalClone,
    `ChronologicalConcrete, `ChronologicalEndToEndCloseout, `ChronologicalModelEquiv, `ChronologicalOwnCount,
    `ChronologicalPorts, `ChronologicalPublicSchedule, `ChronologicalSerial, `ChronologicalWire,
    `ChronologyAlignedRows, `ChronologyCycleFields, `ChronologyPhysical, `ChronologySuccessorBound,
    `CollapsedNetwork, `CompactGraphRows, `CompactNativeRun, `CompactQuery,
    `ConcreteChronologicalGraph, `CopySuccessorTape, `DeliveredTask02, `DiagonalCount,
    `DiagonalReceiver, `DirectoryRaw, `ExactAllRows, `FiberGrouping,
    `FiberIndexSuccessor, `FiberLeastTape, `FiberMatchTape, `FiberSuccessorTape,
    `FrozenCycleRows, `FrozenFiberOrder, `FrozenIndexedWireFields, `FrozenOrdinalCoverage,
    `FrozenOriginalClause, `FrozenReferenceGraph, `FrozenReferenceOrder, `FrozenSerial,
    `FullCloneCertificate, `GeometryRootABI, `IndexedOccurrence, `LiveOccurrence,
    `MeasuredDirectGraphQuery, `MeasuredDirectRows, `MeasuredFrozenGeometry, `MeasuredInverseClock,
    `MeasuredInverseFile, `MeasuredInverseOrdinal, `MeasuredOldLiteral, `MeasuredOriginalRows,
    `MeasuredRowInputs, `NativeBitCopy, `NativeCoefficientWords, `NativeCountedRun,
    `NativeDescriptor, `NativeDispatcher, `NativeEvaluatorClock, `NativeFrozenScalar,
    `NativeLocalBranches, `NativeMatrixWord, `NativeMeasuredSchedule, `NativeOldFieldsExact,
    `NativeOrderedSemantics, `NativeOriginalPrefix, `NativePeakWriter, `NativeRawDispatcher,
    `NativeRowSelector, `NativeRowSigns, `NativeScaleWord, `NativeSeatCoordinates,
    `NativeSmallWords, `NativeWriterJoin, `Occurrence, `OrderedRowBridge,
    `OrderedRowBytes, `OrdinalPartition, `OriginalEdgeEmission, `OriginalEdgeLoop,
    `OriginalEdgeStep, `OriginalMeasuredEdgeCount, `PeakProgramObstruction, `PeakWriterArithmetic,
    `QueryFrame, `RawOwnerTape, `ScheduleClock, `SectionNoWrapInteger,
    `SectionPermittedChoice, `SectionPhysicalCoreSupport, `SectionPhysicalNumbering, `SevenFieldChronologyQuery,
    `VacantFrozenAlignment, `VacantSeatSerialization, `WireDomainDispatch, `WriterInterfaceSeparation,
    `HistogramNativeCompose, `HistogramPacketEndpoint, `ZeroPruning
  ]
