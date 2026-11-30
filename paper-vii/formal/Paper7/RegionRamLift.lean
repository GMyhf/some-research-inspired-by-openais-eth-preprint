import Paper7.RegionRamFrames
import Lean
/-! Transport the existing local D1 and D2 derivations to the open frame
relation. The only replacements are the two step predicates, their six
composition lemmas, and the corresponding inductive macro. All arithmetic,
actual machines, file encodings, and ground computations are shared with
the tape proof. Each new definition or theorem is checked by Lean's kernel. -/
namespace Paper7.RegionHierarchy.Deployment.Demand.RamLift
open Lean Meta Elab Command

def rootName:Name:=`Paper7.RegionHierarchy.Deployment.Demand
def suspendName:Name:=rootName++`Suspend
def targetName:Name:=rootName++`RamFrames
def macroName:Name:=rootName++`D1Frames.Macro

def primitive (n:Name):Option Name:=Id.run do
  for suffix in [`One,`Run,`One.of_return,`One.weaken,`Run.weaken,`done,`advance,`descend] do
    if n==suspendName++suffix then return some (targetName++suffix)
  if macroName.isPrefixOf n then return some (n.replacePrefix macroName (targetName++`Macro))
  return none

def localName (n:Name):Bool:=
  [`Frames,`GroundFrames,`D1Frames,`D2Frames,`BatchFrames].any (fun s=>(rootName++s).isPrefixOf n) ||
  n.toString.startsWith "_private.Paper7.RegionDemand"

abbrev Replacements:=Std.HashMap Name (Option Name)

def rewritten (r:Replacements) (port e:Expr):Expr:=e.replace fun
  | .const n us=>(r[n]?.join).map (fun m=>mkApp (.const m us) port)
  | _=>none

partial def transport (n:Name):StateRefT Replacements MetaM (Option Name):=do
  if let some got:=(←get)[n]? then return got
  if let some m:=primitive n then
    modify (·.insert n (some m));return some m
  if !localName n then return none
  modify (·.insert n none)
  let info←getConstInfo n
  let some v := info.value? | return none
  let deps := info.type.getUsedConstants ++ v.getUsedConstants
  let mut changed:=false
  for d in deps do
    if (←transport d).isSome then changed:=true
  if !changed then return none
  let dst:=if rootName.isPrefixOf n then n.replacePrefix rootName (rootName++`WithRam) else
    `Paper7.RegionHierarchy.Deployment.Demand.WithRam.Internal ++ n
  if !(←getEnv).contains dst then
    let r←get
    withLocalDeclD `port (.const (targetName++`Port) []) fun port=>do
      let type←mkForallFVars #[port] (rewritten r port info.type)
      let value←mkLambdaFVars #[port] (rewritten r port v)
      match info with
      | .thmInfo s=>addDecl (.thmDecl {s with name:=dst,type,value,all:=[dst]})
      | .defnInfo s=>addDecl (.defnDecl {s with name:=dst,type,value,all:=[dst]})
      | _=>throwError "cannot transport declaration {n}"
  modify (·.insert n (some dst));return some dst

elab "ram_frames " names:ident,+ : command=>liftTermElabM do
  let jobs:=names.getElems.map (·.getId)
  let action:StateRefT Replacements MetaM Unit:=do
    for n in jobs do
      unless (←transport n).isSome do throwError "no frame operations in {n}"
  discard <| action.run {}

end Paper7.RegionHierarchy.Deployment.Demand.RamLift
