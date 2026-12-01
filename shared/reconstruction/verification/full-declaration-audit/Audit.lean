import Lean.Util.CollectAxioms
import AffineCompile
import AffineCompileExpr
import AffineCompilePrimitives
import AffineCompileTree
import AffineCostAudit
import AffineCostBits
import AffineCostChecks
import AffineCostCoefficients
import AffineCostExecute
import AffineCostExpr
import AffineCostFraction
import AffineCostMatrix
import AffineCostOutput
import AffineCostRecovery
import AffineCostRows
import AffineEdge
import AffineEdgeAffine
import AffineEdgeCenter
import AffineEdgeChecks
import AffineEdgeCount
import AffineEdgeDimension
import AffineEdgeDual
import AffineEdgeEncoder
import AffineEdgeEncoderData
import AffineEdgeModel
import AffineEdgeOrbit
import AffineEdgeOrbitBoundary
import AffineEdgeOrbitBoundaryLower
import AffineEdgeOrbitCompare
import AffineEdgeOrbitResults
import AffineEdgeOrbitZero
import BareissArithmetic
import BareissArithmeticUnsigned
import BareissHeight
import BareissHeightDense
import BareissHeightEncoder
import BareissPaper
import BareissPaperGenerate
import BareissPaperInput
import BareissPaperMaterialize
import BareissPaperOutput
import BareissPaperTraceCost
import BareissSolver
import BareissSolverBounds
import BareissSolverCore
import BareissSolverCorrect
import BareissSolverCramer
import BareissSolverInteger
import BareissSolverMinors
import BareissSolverTrace
import ColorAlphabetCount
import ColorAlphabetCyclic
import ColorAlphabetField
import ColorAlphabetFinite
import ColorAlphabetLocal
import ColorAlphabetLower
import ColorAlphabetMatching
import ColorAlphabetModel
import ColorAlphabetTensor
import ColorAlphabetTheorem2
import ColorAlphabetUpper
import DeterminantBudget
import ExpansionGraph
import ExpansionGraphBase
import ExpansionGraphCNF
import ExpansionGraphCost
import ExpansionGraphCostConformance
import ExpansionGraphCycle
import ExpansionGraphPerm
import LayoutBudget
import LayoutMismatch
import LayoutMismatchCount
import LayoutMismatchPacking
import LayoutMismatchTensor
import LayoutMoments
import LayoutMomentsHalf
import LayoutMomentsMismatch
import LayoutMomentsPrincipal
import LayoutMomentsSelection
import P2CloseoutA2Actual
import P2CloseoutAudit
import P2CloseoutLiteralLists
import P2PublishedFiltrationBasis
import P2PublishedFiltrationConclude
import P2PublishedFiltrationEq9
import P2PublishedFiltrationIncrement
import P2PublishedFiltrationOrigin
import P2PublishedFiltrationSource
import P2PublishedFiltrationSpaces
import P2PublishedFiltrationTest
import P3BareissBitBackward
import P3BareissBitCells
import P3BareissBitForward
import P3BareissBitPaper
import P3BareissBitRun
import P3WalshAssembly
import P3WalshGeometry
import ReceiverOrderGroupcast
import ReceiverOrderOptimal
import ReceiverOrderPotential
import ReceiverOrderScore
import ReleaseColor
import ReleaseColorCyclic
import ReleaseColorEndpoints
import ReleaseColorGroupcast
import ReleaseColorInterpolation
import ReleaseColorRoundRank
import ReleaseColorSemantics
import ReleaseColorWalsh
import ReleaseLayoutNumerical
import ReleaseLayoutSigned
import ResearchCertificates
import TernaryCode
import TernaryCodeLower
import UnrestrictedRank
import VisitRuntime
import VisitRuntimeAssembly
import VisitRuntimeAudit
import VisitRuntimeCosts
import VisitRuntimeDegree
import VisitRuntimeGraph
import VisitRuntimeNumerical
import VisitRuntimeRank
import VisitSigned
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let owned : Std.HashSet String := Std.HashSet.ofList ["AffineCompile", "AffineCompileExpr", "AffineCompilePrimitives", "AffineCompileTree", "AffineCostAudit", "AffineCostBits", "AffineCostChecks", "AffineCostCoefficients", "AffineCostExecute", "AffineCostExpr", "AffineCostFraction", "AffineCostMatrix", "AffineCostOutput", "AffineCostRecovery", "AffineCostRows", "AffineEdge", "AffineEdgeAffine", "AffineEdgeCenter", "AffineEdgeChecks", "AffineEdgeCount", "AffineEdgeDimension", "AffineEdgeDual", "AffineEdgeEncoder", "AffineEdgeEncoderData", "AffineEdgeModel", "AffineEdgeOrbit", "AffineEdgeOrbitBoundary", "AffineEdgeOrbitBoundaryLower", "AffineEdgeOrbitCompare", "AffineEdgeOrbitResults", "AffineEdgeOrbitZero", "BareissArithmetic", "BareissArithmeticUnsigned", "BareissHeight", "BareissHeightDense", "BareissHeightEncoder", "BareissPaper", "BareissPaperGenerate", "BareissPaperInput", "BareissPaperMaterialize", "BareissPaperOutput", "BareissPaperTraceCost", "BareissSolver", "BareissSolverBounds", "BareissSolverCore", "BareissSolverCorrect", "BareissSolverCramer", "BareissSolverInteger", "BareissSolverMinors", "BareissSolverTrace", "ColorAlphabetCount", "ColorAlphabetCyclic", "ColorAlphabetField", "ColorAlphabetFinite", "ColorAlphabetLocal", "ColorAlphabetLower", "ColorAlphabetMatching", "ColorAlphabetModel", "ColorAlphabetTensor", "ColorAlphabetTheorem2", "ColorAlphabetUpper", "DeterminantBudget", "ExpansionGraph", "ExpansionGraphBase", "ExpansionGraphCNF", "ExpansionGraphCost", "ExpansionGraphCostConformance", "ExpansionGraphCycle", "ExpansionGraphPerm", "LayoutBudget", "LayoutMismatch", "LayoutMismatchCount", "LayoutMismatchPacking", "LayoutMismatchTensor", "LayoutMoments", "LayoutMomentsHalf", "LayoutMomentsMismatch", "LayoutMomentsPrincipal", "LayoutMomentsSelection", "P2CloseoutA2Actual", "P2CloseoutAudit", "P2CloseoutLiteralLists", "P2PublishedFiltrationBasis", "P2PublishedFiltrationConclude", "P2PublishedFiltrationEq9", "P2PublishedFiltrationIncrement", "P2PublishedFiltrationOrigin", "P2PublishedFiltrationSource", "P2PublishedFiltrationSpaces", "P2PublishedFiltrationTest", "P3BareissBitBackward", "P3BareissBitCells", "P3BareissBitForward", "P3BareissBitPaper", "P3BareissBitRun", "P3WalshAssembly", "P3WalshGeometry", "ReceiverOrderGroupcast", "ReceiverOrderOptimal", "ReceiverOrderPotential", "ReceiverOrderScore", "ReleaseColor", "ReleaseColorCyclic", "ReleaseColorEndpoints", "ReleaseColorGroupcast", "ReleaseColorInterpolation", "ReleaseColorRoundRank", "ReleaseColorSemantics", "ReleaseColorWalsh", "ReleaseLayoutNumerical", "ReleaseLayoutSigned", "ResearchCertificates", "TernaryCode", "TernaryCodeLower", "UnrestrictedRank", "VisitRuntime", "VisitRuntimeAssembly", "VisitRuntimeAudit", "VisitRuntimeCosts", "VisitRuntimeDegree", "VisitRuntimeGraph", "VisitRuntimeNumerical", "VisitRuntimeRank", "VisitSigned"]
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
