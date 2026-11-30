import CP131.ActualDivisionPoles
import CP131.ActualDivisionTests
import CP131.ActualDivisionWrites
import CP131.PhysicalWriteExamples
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned : Array String := #["CP131.ActualDivision", "CP131.ActualDivisionPhysical", "CP131.ActualDivisionPoles",
    "CP131.ActualDivisionTests", "CP131.ActualDivisionWrites", "CP131.PhysicalWrites", "CP131.PhysicalWriteExamples"]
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
  liftIO <| IO.FS.createDirAll "evidence/actual"
  liftIO <| IO.FS.writeFile "evidence/actual/declarations.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  liftIO <| IO.FS.writeFile "evidence/actual/axioms.txt"
    (String.intercalate "\n" (dependencies.axioms.toList.map Name.toString) ++ "\n")
  if !failures.isEmpty then
    throwError "Nonstandard axiom dependencies: {String.intercalate "; " failures.toList}"
  logInfo m!"All project declarations: {rows.size - 1}; theorems: {theoremCount}; nonstandard axiom dependencies: 0"
