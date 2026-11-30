import Lean
open Lean Elab Command

/-- Actual imported local kernels, including private and generated constants. -/
elab "#audit_callback_modules" rs:str* : command => do
  let env ← getEnv
  let roots ← rs.mapM fun r => IO.FS.realPath (System.FilePath.mk r.getString)
  let mut decls : Array Name := #[]
  let mut stats : Array Json := #[]
  for m in env.allImportedModuleNames do
    let path ← IO.FS.realPath (← findOLean m)
    if roots.any (fun r => r.components.isPrefixOf path.components) then
      let some idx := env.getModuleIdx? m | throwError "no index for {m}"
      let cs := env.header.moduleData[idx.toNat]!.constants
      stats := stats.push (Json.mkObj [("module",toJson m.toString),("decls",toJson cs.size)])
      for c in cs do
        unless (env.find? c.name).isSome do throwError "missing kernel constant {c.name}"
        decls := decls.push c.name
  unless 0 < decls.size do throwError "empty local audit"
  let (_, s) := ((decls.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "nonstandard axiom {a}"
  logInfo m!"CALLBACK_AUDIT {Json.compress (Json.mkObj [("modules",toJson stats),
      ("decls",toJson decls.size),("axioms",toJson (s.axioms.map Name.toString)),
      ("visited",toJson s.visited.size)])}"

elab "#audit_callback_imports" : command => do
  let deps ← (← getEnv).allImportedModuleNames.mapM fun m => do
    let p ← findOLean m
    pure <| Json.mkObj [("module",toJson m.toString),("path",toJson p.toString)]
  logInfo m!"CALLBACK_DEPS {Json.compress (toJson deps)}"
