import Lean

open Lean Elab Command

elab "#strict_audit_module " mod:ident : command => do
  let env ← getEnv
  let moduleName := mod.getId
  let some idx := env.getModuleIdx? moduleName
    | throwError "module not imported: {moduleName}"
  let data := env.header.moduleData[idx.toNat]!
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut report : Array Json := #[]
  for c in data.constants do
    let name := c.name
    unless (env.find? name).isSome do
      throwError "kernel constant unavailable: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} in {name}"
    report := report.push <| Json.mkObj [
      ("name", toJson name.toString),
      ("axioms", toJson (axioms.map Name.toString))]
  logInfo m!"SHARP_AUDIT {Json.compress (Json.mkObj [
    ("module", toJson moduleName.toString),
    ("decls", toJson report)])}"


/-- Actual imported module closure observed by Lean, to bind hashes to loaded modules. -/
elab "#strict_audit_dependencies" : command => do
  let deps ← (← getEnv).allImportedModuleNames.mapM fun m => do
    let path ← findOLean m
    pure <| Json.mkObj [("module", toJson m.toString), ("path", toJson path.toString)]
  logInfo m!"SHARP_DEPS {Json.compress (toJson deps)}"

/-- Audit every loaded declaration from an explicitly bound object root in
one traversal. The shared visited set avoids repeating a large transitive
proof walk for every imported project declaration. -/
elab "#strict_audit_object_root " root:str : command => do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let expected ← IO.FS.realPath (System.FilePath.mk root.getString)
  let mut decls : Array Name := #[]
  let mut stats : Array Json := #[]
  for m in env.allImportedModuleNames do
    let obj ← IO.FS.realPath (← findOLean m)
    if expected.components.isPrefixOf obj.components then
      let some idx := env.getModuleIdx? m
        | throwError "module index unavailable: {m}"
      let selected := env.header.moduleData[idx.toNat]!.constants
      stats := stats.push (Json.mkObj [("module", toJson m.toString),
                                      ("declarations", toJson selected.size)])
      for c in selected do
        unless (env.find? c.name).isSome do
          throwError "kernel constant unavailable: {c.name}"
        decls := decls.push c.name
  unless 0 < stats.size ∧ 0 < decls.size do
    throwError "no audited modules or no declarations"
  let (_, s) := ((decls.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless allowed.contains a do
      throwError "unapproved axiom in transitive closure: {a}"
  logInfo m!"SHARP_PROJECT_AUDIT {Json.compress (Json.mkObj [
    ("modules", toJson stats), ("declarations", toJson decls.size),
    ("transitively_visited", toJson s.visited.size),
    ("axioms", toJson (s.axioms.map Name.toString))])}"
