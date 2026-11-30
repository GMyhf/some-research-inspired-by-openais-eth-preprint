import Paper7.GenericNativeFileNodes

/-! One ordinary polynomial-time compiler consumes the given Boolean
gate file and the public four-entry native macro library. It physically
copies and renames every primitive gate and writes each output alias.
The first macro is a wire; the others are false, true and NAND. -/
noncomputable section
namespace Paper7.GenericNative.FileCompiler
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NormalBarrier.QuotientRecovery FileRefs FileNodes
attribute [local irreducible] Prints Computes

structure Template where
  body : List Node
  result : Ref
  valid : ∀r∈body,∀a∈r.refs,∀n,a=.input n→n<2
  result_valid : ∀n,result=.input n→n<2
def Template.file (t : Template) := pair (FoldFiles.frames (t.body.map Node.file)) t.result.code

structure Library where
  entry : Bool → Bool → Template
def Library.file (l : Library) := pair (l.entry false false).file
  (pair (l.entry false true).file (pair (l.entry true false).file (l.entry true true).file))

structure Site where
  name : Word
  first : Bool
  second : Bool
  left : Word
  right : Word
def Site.file (s : Site) := pair s.name (pair [s.first] (pair [s.second] (pair s.left s.right)))

structure Task where
  lib : Library
  site : Site
def Task.source (p : Task) := pair p.lib.file p.site.file
def Task.template (p : Task) := p.lib.entry p.site.first p.site.second
def Task.call (p : Task) : MacroFile where
  env:=⟨p.site.name,[p.site.left,p.site.right]⟩
  body:=p.template.body
  result:=p.template.result
  valid:=by intro r hr a ha n hn;exact p.template.valid r hr a ha n hn
  result_valid:=by intro n h;exact p.template.result_valid n h
def Task.output (p : Task) := pair p.site.name p.call.output

theorem selected : Prints Task.source (Template.file ∘ Task.template) := by
  let s:=copy Task.source
  let a:=s.first.first
  let b:=s.first.second.first
  let c:=s.first.second.second.first
  let d:=s.first.second.second.second
  have no:=NativeDfsLeaf.MaskFile.choose s.second.second.second.first b a
  have yes:=NativeDfsLeaf.MaskFile.choose s.second.second.second.first d c
  apply (NativeDfsLeaf.MaskFile.choose s.second.second.first yes no).congr
  intro p
  cases h:p.site.first <;> cases k:p.site.second <;> simp [Task.template,h,k]

theorem step : Prints Task.source Task.output := by
  let s:=copy Task.source
  have args : Prints Task.source (fun p=>FoldFiles.frames [p.site.left,p.site.right]) :=
    s.second.second.second.second.first.both
      (s.second.second.second.second.second.both (constant Task.source []))
  have env : Prints Task.source (fun p=>p.call.env.file) := s.second.first.both args
  have request : Prints Task.source (MacroFile.source ∘ Task.call) := env.both selected
  have expanded:=request.then_ (FileNodes.instantiate.reindex Task.call)
  exact s.second.first.both expanded

structure ProgramFile where
  lib : Library
  gates : List Site
def ProgramFile.source (p : ProgramFile) := pair p.lib.file (FoldFiles.frames (p.gates.map Site.file))
def ProgramFile.task (p : FileMap.At ProgramFile.gates) : Task := ⟨p.1.lib,p.1.gates[p.2]⟩
def ProgramFile.output (p : ProgramFile) := FoldFiles.frames
  ((List.finRange p.gates.length).map (fun j=>(ProgramFile.task ⟨p,j⟩).output))

theorem compile : Prints ProgramFile.source ProgramFile.output :=
  FileMap.map_file (Library.file ∘ ProgramFile.lib) ProgramFile.gates Site.file _
    (step.reindex ProgramFile.task)

theorem charged_output :
    ∃C e : ℕ,∀p,(ProgramFile.output p).length≤C*((ProgramFile.source p).length+1)^e := compile.size_bound

#print axioms compile
#print axioms charged_output
end Paper7.GenericNative.FileCompiler
