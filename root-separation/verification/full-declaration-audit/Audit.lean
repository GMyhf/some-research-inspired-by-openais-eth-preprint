import Lean.Util.CollectAxioms
import BalancedUnion
import BangCore
import BooleanMeasurement
import CertifiedBarrier
import CommonMatchingSelection
import ConcreteRankAudit
import CutoffExample
import EmpiricalCutMoments
import EscapeCubicBitEvaluator
import EscapeIndexedScan
import EscapeProductBitWork
import EscapeRationalProduct
import EscapeRipple
import ExpanderBarrier
import FiniteGrowth
import FiniteMoments
import FiniteSelection
import FixedSchedule
import FourthPaperReview
import FullGroupBarrier
import GraphCutMoments
import GroupProducts
import GuardedBarrier
import HermiteJetTransport
import HuberCorrelation
import HuberEdgeCorrelation
import HuberPotential
import IndependentThinning
import IndexedExecutionCharge
import IntegralOutputTransfer
import LocalVariance
import LogarithmicBudget
import MainClonedCNF
import MainIncidence
import MatchingCore
import MatchingThinning
import MenuBounds
import NativeJetEvaluation
import OccurrenceMaterializationCharge
import OverlappingRank
import PTAdmissibility
import PTEntryBridge
import PTHermiteGuard
import PTMainRoute
import PTPacking
import PTPreprocess
import PTThreshold
import PTWireTopology
import PinnedCNF
import PowerCost
import PrecisionLattice
import PrecisionReconstructionResidue
import PreprocessingThresholds
import ProductVariance
import ProjectionDiagonal
import PublicSparseExternalCharge
import PublicSparseRun
import RetunedLayout
import RootEntry
import RootExecution
import RootExecutionDriver
import RootGraphs
import RootIncidence
import RootLayout
import RootPacking
import RootParameters
import RootProgram
import S11ChildPorts
import S11DFSWork
import S11Geometric
import S11GridValuation
import S11Interpolation
import S11Kernel
import S11Lift
import S11Literal
import S11ModeDFS
import S11ModeIdentity
import S11Modes
import S11NativeKernel
import S11NativeModes
import S11NativeWindow
import S11Partition
import S11ProbeErrors
import S11Probes
import S11Schedule
import S11ShellCounts
import S11Taper
import S11TaperLoss
import S11TraceCore
import S11TupleCodec
import S11Upper
import S11Wires
import S6Asymptotic
import S6Bridge
import S6Cells
import S6Fair
import S6Feasible
import S6IntegerGate
import S6Iterators
import S6LabelPlacement
import S6Matching
import S6Orbit
import S6Packing
import S6Placement
import S6Published
import S6Spectrum
import S6Swap
import S6Trace
import S6Tune
import S6Upper
import S6UpperCost
import S6UpperTail
import S6UpperWindow
import S7Arithmetic
import S7Decoder
import S7Grid
import S7Precision
import S7ShellAverage
import S7Valuation
import S7Window
import S8Certificates
import S8CertifiedPlacement
import S8Conflicts
import S8CrossRoute
import S8DChild
import S8DPacketCount
import S8DPacketSlots
import S8DPadding
import S8DeterministicPlacement
import S8DoubleSampling
import S8PinConflicts
import S8Placement
import S8PlacementSampling
import S8PortDegrees
import S8Prefix
import S8PrefixScore
import S8Preprocessing
import S8Primitive
import S8Simple
import S8Triangle
import SeparatedRank
import SolverAffinePackets
import SolverBaseCount
import SolverChildCompatibility
import SolverChildren
import SolverCoefficientOrder
import SolverColumnPorts
import SolverConcreteRoot
import SolverCoordinates
import SolverCountingCorrectness
import SolverCrossingColumns
import SolverCrossingSum
import SolverDeformation
import SolverIntegralArithmetic
import SolverKernelWords
import SolverLayout
import SolverNativeAffine
import SolverNativeRecovery
import SolverNativeRun
import SolverNetwork
import SolverOddLocalization
import SolverPacket
import SolverPacketCompatibility
import SolverPacketIntegral
import SolverPacketProduct
import SolverPacketWords
import SolverParentCompatibility
import SolverParentWords
import SolverPhysicalModes
import SolverPhysicalRows
import SolverPhysicalSample
import SolverPinnedCorrectness
import SolverPolynomialChoice
import SolverPortPartition
import SolverProbes
import SolverReadout
import SolverRecursion
import SolverRoot
import SolverRootRun
import SolverRowApproximation
import SolverRowPartition
import SolverScalarValuation
import SolverSchedule
import SolverValuation
import SourceBarrier
import SourceCoordinates
import SourceDensity
import ThinningBlockBounds
import edge_certificate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let owned : Std.HashSet String := Std.HashSet.ofList ["BalancedUnion", "BangCore", "BooleanMeasurement", "CertifiedBarrier", "CommonMatchingSelection", "ConcreteRankAudit", "CutoffExample", "EmpiricalCutMoments", "EscapeCubicBitEvaluator", "EscapeIndexedScan", "EscapeProductBitWork", "EscapeRationalProduct", "EscapeRipple", "ExpanderBarrier", "FiniteGrowth", "FiniteMoments", "FiniteSelection", "FixedSchedule", "FourthPaperReview", "FullGroupBarrier", "GraphCutMoments", "GroupProducts", "GuardedBarrier", "HermiteJetTransport", "HuberCorrelation", "HuberEdgeCorrelation", "HuberPotential", "IndependentThinning", "IndexedExecutionCharge", "IntegralOutputTransfer", "LocalVariance", "LogarithmicBudget", "MainClonedCNF", "MainIncidence", "MatchingCore", "MatchingThinning", "MenuBounds", "NativeJetEvaluation", "OccurrenceMaterializationCharge", "OverlappingRank", "PTAdmissibility", "PTEntryBridge", "PTHermiteGuard", "PTMainRoute", "PTPacking", "PTPreprocess", "PTThreshold", "PTWireTopology", "PinnedCNF", "PowerCost", "PrecisionLattice", "PrecisionReconstructionResidue", "PreprocessingThresholds", "ProductVariance", "ProjectionDiagonal", "PublicSparseExternalCharge", "PublicSparseRun", "RetunedLayout", "RootEntry", "RootExecution", "RootExecutionDriver", "RootGraphs", "RootIncidence", "RootLayout", "RootPacking", "RootParameters", "RootProgram", "S11ChildPorts", "S11DFSWork", "S11Geometric", "S11GridValuation", "S11Interpolation", "S11Kernel", "S11Lift", "S11Literal", "S11ModeDFS", "S11ModeIdentity", "S11Modes", "S11NativeKernel", "S11NativeModes", "S11NativeWindow", "S11Partition", "S11ProbeErrors", "S11Probes", "S11Schedule", "S11ShellCounts", "S11Taper", "S11TaperLoss", "S11TraceCore", "S11TupleCodec", "S11Upper", "S11Wires", "S6Asymptotic", "S6Bridge", "S6Cells", "S6Fair", "S6Feasible", "S6IntegerGate", "S6Iterators", "S6LabelPlacement", "S6Matching", "S6Orbit", "S6Packing", "S6Placement", "S6Published", "S6Spectrum", "S6Swap", "S6Trace", "S6Tune", "S6Upper", "S6UpperCost", "S6UpperTail", "S6UpperWindow", "S7Arithmetic", "S7Decoder", "S7Grid", "S7Precision", "S7ShellAverage", "S7Valuation", "S7Window", "S8Certificates", "S8CertifiedPlacement", "S8Conflicts", "S8CrossRoute", "S8DChild", "S8DPacketCount", "S8DPacketSlots", "S8DPadding", "S8DeterministicPlacement", "S8DoubleSampling", "S8PinConflicts", "S8Placement", "S8PlacementSampling", "S8PortDegrees", "S8Prefix", "S8PrefixScore", "S8Preprocessing", "S8Primitive", "S8Simple", "S8Triangle", "SeparatedRank", "SolverAffinePackets", "SolverBaseCount", "SolverChildCompatibility", "SolverChildren", "SolverCoefficientOrder", "SolverColumnPorts", "SolverConcreteRoot", "SolverCoordinates", "SolverCountingCorrectness", "SolverCrossingColumns", "SolverCrossingSum", "SolverDeformation", "SolverIntegralArithmetic", "SolverKernelWords", "SolverLayout", "SolverNativeAffine", "SolverNativeRecovery", "SolverNativeRun", "SolverNetwork", "SolverOddLocalization", "SolverPacket", "SolverPacketCompatibility", "SolverPacketIntegral", "SolverPacketProduct", "SolverPacketWords", "SolverParentCompatibility", "SolverParentWords", "SolverPhysicalModes", "SolverPhysicalRows", "SolverPhysicalSample", "SolverPinnedCorrectness", "SolverPolynomialChoice", "SolverPortPartition", "SolverProbes", "SolverReadout", "SolverRecursion", "SolverRoot", "SolverRootRun", "SolverRowApproximation", "SolverRowPartition", "SolverScalarValuation", "SolverSchedule", "SolverValuation", "SourceBarrier", "SourceCoordinates", "SourceDensity", "ThinningBlockBounds", "edge_certificate"]
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut overall : Array String := #["module\tdeclaration\tkind"]
  let mut counts : Array String := #["module\tdeclarations\ttheorems"]
  let mut roots : Array Name := #[]
  let mut direct := 0
  let mut theorems := 0
  let mut present := 0
  let mut distinct : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let key := env.header.moduleNames[i]!.toString
    if owned.contains key then
      present := present + 1
      let cs := env.header.moduleData[i]!.constants
      let mut ts := 0
      for c in cs do
        distinct := distinct.insert c.name
        let k := match c with
          | .axiomInfo _ => "axiom"
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
        if k == "axiom" then throwError m!"Unexpected stored axiom {c.name} in {key}"
        if k == "theorem" then ts := ts + 1
        if (env.getModuleIdxFor? c.name).map (fun n => n.toNat) == some i then
          roots := roots.push c.name
        else
          direct := direct + 1
          let ds := match c with
            | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
            | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
            | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
            | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
            | .ctorInfo v => v.type.getUsedConstants
            | .recInfo v => v.type.getUsedConstants
            | .axiomInfo v => v.type.getUsedConstants
            | .quotInfo _ => #[]
          roots := roots ++ ds
        overall := overall.push s!"{key}\t{c.name}\t{k}"
      theorems := theorems + ts
      counts := counts.push s!"{key}\t{cs.size}\t{ts}"
  unless present == owned.size do throwError m!"Missing owned modules"
  let (_, ax) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  unless ax.axioms.all (fun n => allowed.contains n) do
    throwError m!"Unexpected axiom dependencies: {ax.axioms}"
  liftIO do
    IO.FS.writeFile "declarations-by-module.tsv" (String.intercalate "\n" overall.toList ++ "\n")
    IO.FS.writeFile "module-counts.tsv" (String.intercalate "\n" counts.toList ++ "\n")
  logInfo m!"FULL modules={present} declarations={overall.size-1} theorems={theorems} distinctNames={distinct.size} extraRowsAuditedFromStoredBodies={direct} axioms={ax.axioms}"
