import Lean.Util.CollectAxioms
import Lean.Elab.Command
import CanonicalPacketFullClock
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned : Array String := #["CanonicalPacketFullClock", "CanonicalPacketExactResidue", "CanonicalPacketReceiver", "CanonicalPacketBound", "ChronologicalEndToEndCloseout", "ChronologicalModelEquiv", "ChronologicalConcrete", "ChronologicalOwnCount", "CompactNativeRun", "OrderedRowBridge", "BackendScalar", "CollapsedNetwork", "DiagonalReceiver", "ChronologySuccessorBound", "ChronologyPhysical", "BareChronologyCertificate", "ActualOldRowBits", "ActualOldRowLocator", "MeasuredInverseFile", "MeasuredInverseClock", "MeasuredInverseOrdinal", "MeasuredOldLiteral", "MeasuredOriginalRows", "MeasuredRowInputs", "OriginalMeasuredEdgeCount", "CP131.DiagonalSourceMeasures", "OriginalEdgeStep", "OriginalEdgeLoop", "OriginalEdgeEmission", "GeometryRootABI", "MeasuredFrozenGeometry", "FrozenIndexedWireFields", "FrozenReferenceGraph", "FrozenReferenceOrder", "FullCloneCertificate", "CertifiedCloneOrder", "CompactQuery", "ChronologicalClone", "NativeSeatCoordinates", "CompactGraphRows", "QueryFrame", "VacantSeatSerialization", "OrderedRowBytes", "DirectoryRaw", "VacantFrozenAlignment", "NativeOriginalPrefix", "FrozenOrdinalCoverage", "FrozenFiberOrder", "FrozenCycleRows", "CertifiedCycleRows", "FrozenSerial", "ChronologicalSerial", "FiberGrouping", "FiberIndexSuccessor", "OrdinalPartition", "FrozenOriginalClause", "CertificateBytes", "CopySuccessorTape", "CertifiedFiberResult", "CertifiedFiberTape", "RawOwnerTape", "CertificateTapeLookup", "CertificateOffsets", "FiberLeastTape", "FiberMatchTape", "FiberSuccessorTape", "CertificateCurrentTape", "CertifiedFiberExact", "ChronologicalActualDispatch", "ConcreteChronologicalGraph", "MeasuredDirectRows", "MeasuredDirectGraphQuery", "SevenFieldChronologyQuery", "ChronologyAlignedRows", "ChronologyCycleFields", "ExactAllRows", "WireDomainDispatch", "NativeOldFieldsExact", "NativeMeasuredSchedule", "CP131.DiagonalUniformHeader", "CP131.DiagonalPhysicalHeaders", "CP131.DiagonalRawHeaders", "CP131.DiagonalPublicProgram", "CP131.DiagonalProgramBounds", "NativeRawDispatcher", "NativeRowSelector", "NativeRowSigns", "NativeDescriptor", "NativeLocalBranches", "NativeDispatcher", "NativeCoefficientWords", "NativeMatrixWord", "NativeScaleWord", "NativeSmallWords", "ChronologicalPublicSchedule", "NativeOrderedSemantics", "NativeFrozenScalar", "NativeCountedRun", "NativeEvaluatorClock", "DeliveredTask02", "DiagonalCount", "CP131.DiagonalReplyClock", "CP131.DiagonalNativeBackend", "ChronologicalActualProtocol", "ScheduleClock", "ChronologicalCanonicalGeometry", "ChronologicalWire", "ChronologicalPorts"]
  for name in owned do
    unless env.header.moduleNames.any (fun n => n.toString == name) do
      throwError s!"Missing imported owned module {name}"
  let ownedSet : Std.HashSet String := owned.foldl (fun acc s => acc.insert s) {}
  let ownedModules := env.header.moduleNames.map (fun n => ownedSet.contains n.toString)
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array String := #["module\tdeclaration\tkind"]
  let mut roots : Array Name := #[]
  let mut failures : Array String := #[]
  let mut theoremCount := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if ownedModules[idx.toNat]! then
        let kind := match info with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .quotInfo _ => "quotient"
        if kind == "theorem" then theoremCount := theoremCount + 1
        roots := roots.push name
        rows := rows.push s!"{modName}\t{name}\t{kind}"
  liftIO do
    let out ← IO.getStdout
    out.putStrLn s!"Collected {roots.size} owned declarations; traversing checked axiom dependencies"
    out.flush
  -- A shared visited set traverses the checked dependency graph exactly once.
  -- Every project constant is a root, including private and generated constants.
  let (_, dependencies) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in dependencies.axioms do
    if !allowed.contains a then failures := failures.push a.toString
  liftIO <| IO.FS.writeFile "all-declarations.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  liftIO <| IO.FS.writeFile "all-axioms.txt"
    (String.intercalate "\n" (dependencies.axioms.toList.map Name.toString) ++ "\n")
  if !failures.isEmpty then
    throwError "Nonstandard axiom dependencies: {String.intercalate "; " failures.toList}"
  logInfo m!"All project declarations: {rows.size - 1}; theorems: {theoremCount}; nonstandard axiom dependencies: 0"
