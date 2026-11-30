import Lean.Util.CollectAxioms
import P6C1DualRailCompiler
import P6C1DualRailReduction
import P6C1LegalSource
import P6C1LinearBounds
import P6C1NativeCompiler
import P6C1NativeCompilerFixtures
import P6C1NativeRails
import P6C1NativeTopology
import P6C1PhysicalSource

open Lean Elab Command
set_option maxRecDepth 10000
run_cmd
  let env ← getEnv
  let wanted : Std.HashSet String := Std.HashSet.ofList ["P6C1DualRailCompiler", "P6C1DualRailReduction", "P6C1LegalSource", "P6C1LinearBounds", "P6C1NativeCompiler", "P6C1NativeCompilerFixtures", "P6C1NativeRails", "P6C1NativeTopology", "P6C1PhysicalSource"]
  for m in wanted.toList do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  let mut names : Array Name := #[]
  let mut thms : Nat := 0
  let mut postulates : Array Name := #[]
  for (n, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if wanted.contains (env.header.moduleNames[idx.toNat]!).toString then
        names := names.push n
        if info matches .thmInfo _ then thms := thms + 1
        if info matches .axiomInfo _ then postulates := postulates.push n
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  if !postulates.isEmpty || !s.axioms.all (fun n => allowed.contains n) then
    throwError "unexpected axioms {s.axioms}, newly declared axioms {postulates}"
  logInfo m!"AUDITED declarations={names.size} theoremDeclarations={thms} localAxioms={postulates.size} transitiveAxioms={s.axioms}"

#check Paper6.C1.local_table_universality
#print axioms Paper6.C1.local_table_universality

#check Paper6.C1.original_f1_uncontracted_c1
#print axioms Paper6.C1.original_f1_uncontracted_c1

#check Paper6.C1.original_oriented_pin_c1
#print axioms Paper6.C1.original_oriented_pin_c1

#check Paper6.C1.run_preloaded_correct_and_cost
#print axioms Paper6.C1.run_preloaded_correct_and_cost

#check Paper6.C1.compile_work_exact
#print axioms Paper6.C1.compile_work_exact

#check Paper6.C1.same_schedule_nat_mod
#print axioms Paper6.C1.same_schedule_nat_mod

#check Paper6.C1.Regression.physical_shared_dag_one_bit_words
#print axioms Paper6.C1.Regression.physical_shared_dag_one_bit_words
