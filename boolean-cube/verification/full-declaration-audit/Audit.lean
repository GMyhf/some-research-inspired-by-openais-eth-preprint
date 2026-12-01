import Lean.Util.CollectAxioms
import BooleanCube
import BooleanCube.Asymmetric
import BooleanCube.AsymmetricLower
import BooleanCube.AsymmetricResults
import BooleanCube.BilinearBudget
import BooleanCube.Binomial
import BooleanCube.Budget
import BooleanCube.Certificates
import BooleanCube.Invariant
import BooleanCube.Layers
import BooleanCube.MatrixCertificates
import BooleanCube.Moderate
import BooleanCube.RealBudget
import BooleanCube.Reduction
import BooleanCube.Splines
import BooleanCube.Symmetric
import BooleanCube.SymmetricAnalysis
import BooleanCube.SymmetricDegree
import BooleanCube.SymmetricLayers
import BooleanCube.TailReflection
import BooleanCube.TailThreshold
import BooleanCube.Unrestricted
import BooleanCube.Walsh
import BooleanCube.WeightedTail
import Paper1Eq18
import Paper1EvalKernel
import Paper1EvalSlab
import Paper1GammaTen
import Paper1InputTestSpace
import Paper1LiteralAssembly
import Paper1LiteralBudget
import Paper1LiteralCut
import Paper1LiteralEq9
import Paper1LiteralPeriod
import Paper1LiteralPeriodCost
import Paper1ModelCorrespondence
import Paper1VirtualGaps
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let owned : Std.HashSet String := Std.HashSet.ofList ["BooleanCube", "BooleanCube.Asymmetric", "BooleanCube.AsymmetricLower", "BooleanCube.AsymmetricResults", "BooleanCube.BilinearBudget", "BooleanCube.Binomial", "BooleanCube.Budget", "BooleanCube.Certificates", "BooleanCube.Invariant", "BooleanCube.Layers", "BooleanCube.MatrixCertificates", "BooleanCube.Moderate", "BooleanCube.RealBudget", "BooleanCube.Reduction", "BooleanCube.Splines", "BooleanCube.Symmetric", "BooleanCube.SymmetricAnalysis", "BooleanCube.SymmetricDegree", "BooleanCube.SymmetricLayers", "BooleanCube.TailReflection", "BooleanCube.TailThreshold", "BooleanCube.Unrestricted", "BooleanCube.Walsh", "BooleanCube.WeightedTail", "Paper1Eq18", "Paper1EvalKernel", "Paper1EvalSlab", "Paper1GammaTen", "Paper1InputTestSpace", "Paper1LiteralAssembly", "Paper1LiteralBudget", "Paper1LiteralCut", "Paper1LiteralEq9", "Paper1LiteralPeriod", "Paper1LiteralPeriodCost", "Paper1ModelCorrespondence", "Paper1VirtualGaps"]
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
