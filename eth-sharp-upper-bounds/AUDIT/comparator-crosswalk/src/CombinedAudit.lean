import Lean.Util.CollectAxioms
import CrosswalkComparator
import ComparatorInputOrder
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let owned : Std.HashSet String := Std.HashSet.ofList ["ActualGetD24","ActualTape24","PrimitiveTrimFixture24","VisitedTrimFixture24","CountWordFixture24","ComparatorBinaryFixture24","ComparatorCNFSpec","ComparatorInputBridge","ComparatorInputOrder","ComparatorInputEndpoint","MachineCrosswalk","NativeRunBridge","FileCallMiddle","FileCallHalt","InputSetup","NativeInputSetup","OutputFinish","CrosswalkCountWord","CrosswalkResources","CrosswalkTime","CrosswalkNumeric","CrosswalkStitch","CrosswalkLayout","CrosswalkFull","CrosswalkComparator"]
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
  logInfo m!"FULL modules={present} declarations={overall.size-1} theorems={theorems} distinctNames={distinct.size} extraRowsAuditedFromStoredBodies={direct} axioms={ax.axioms}"
