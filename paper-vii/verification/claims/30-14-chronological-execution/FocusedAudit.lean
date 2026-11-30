import Lean.Util.CollectAxioms
import CanonicalPacketFullClock
import Paper7.NativeDfsOriginalRate
import HistogramNativeCompose
import HistogramPacketEndpoint
import HistogramActualDispatch
import HistogramRowSemantics
import HistogramFastHeader
import HistogramPostPublic
import HistogramPostprocessor
import HistogramSlice
import HistogramSemiring
import HistogramEntryFile
import HistogramDispatch
import HistogramDigits
import HistogramFastHeaderCore
import ChronologyFastHeader
import HistogramFastCompose

open Lean Elab Command
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
run_cmd
  let env ← getEnv
  let ownedModules : List String := ["HistogramNativeCompose", "HistogramPacketEndpoint", "HistogramActualDispatch", "HistogramRowSemantics", "HistogramFastHeader", "HistogramPostPublic", "HistogramPostprocessor", "HistogramSlice", "HistogramSemiring", "HistogramEntryFile", "HistogramDispatch", "HistogramDigits", "HistogramFastHeaderCore", "ChronologyFastHeader", "HistogramFastCompose"]
  let checks : List Name := [`Paper7.DiagonalCompose.HistogramNativeCompose.compact_chronological_count, `Paper7.DiagonalCompose.HistogramNativeCompose.compact_chronological_packet]
  let std := [`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  for (n, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? n then
      let key := (env.header.moduleNames[index.toNat]!).toString
      if ownedModules.contains key then
        if info matches .axiomInfo _ then throwError "New/invalid local axiom {n} in {key}"
        let (d,t) := counts.getD key (0,0)
        let k := if info matches .thmInfo _ then 1 else 0
        counts := counts.insert key (d+1,t+k)
        names := names.push n
  let mut theorems := 0
  for key in ownedModules do
    let (d,t) := counts.getD key (0,0)
    if d == 0 then throwError "Owned module has no declarations: {key}"
    theorems := theorems + t
    logInfo m!"MODULE {key}: {d} declarations, {t} theorems"
  for n in checks do
    let ninfo ← match env.find? n with
      | some ninfo => pure ninfo
      | none => throwError "Endpoint does not exist: {n}"
    let ((), ax) := ((Lean.CollectAxioms.collect n).run env).run {}
    unless ax.axioms.all (fun a => std.contains a) do
      throwError m!"Extra axiom in endpoint {n}: {ax.axioms}"
    logInfo m!"CHECK {n} : {ninfo.type} axioms={ax.axioms}"
  let (_,ax) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  unless ax.axioms.all (fun a => std.contains a) do
    throwError m!"Extra axiom in full union: {ax.axioms}"
  logInfo m!"AUDITED modules={ownedModules.length} declarations={names.size} theorems={theorems} transitiveAxioms={ax.axioms}"
