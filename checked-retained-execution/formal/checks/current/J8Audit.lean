import Lean.Util.CollectAxioms
import J8R120DirectPrinted
import J8R120GraphPack
import J8R120PublicFullRoster

open Lean Elab Command
set_option maxRecDepth 10000
run_cmd
  let env ← getEnv
  let wanted : Std.HashSet String := Std.HashSet.ofList ["J8R120DirectPrinted", "J8R120GraphPack", "J8R120PublicFullRoster"]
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

#check J9R20SameFile.same_public_full_roster_decodes_all_signs
#print axioms J9R20SameFile.same_public_full_roster_decodes_all_signs

#check J9R20SameFile.public_full_word_is_printed
#print axioms J9R20SameFile.public_full_word_is_printed

#check J9R20SameFile.fixed_printed_full_roster_decodes_all_signs
#print axioms J9R20SameFile.fixed_printed_full_roster_decodes_all_signs

#check J9R21Implication.literalFullRosterAssertion
#print axioms J9R21Implication.literalFullRosterAssertion

#check J9R21Implication.cubic_graph_implication_fixed_full_J8
#print axioms J9R21Implication.cubic_graph_implication_fixed_full_J8
