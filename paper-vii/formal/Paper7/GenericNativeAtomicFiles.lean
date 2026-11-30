import Paper7.GenericNativeGiven

/-! A uniform public decoder generator is executed once per public
index. Its actual primitive files are instantiated and concatenated by
one polynomial multi-tape compiler. All calls refer to one atomic input
wire; no private value enters this construction. -/
noncomputable section
namespace Paper7.GenericNative.AtomicFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NormalBarrier.QuotientRecovery
open FileRefs FileNodes FileCompiler
attribute [local irreducible] Prints Computes

def atomName : Word := [false,false]

variable {α : Type} {S : Signature} {T : Truth S}
variable (width : α → ℕ) (D : (a : α) → Decoder S T (width a)) (opcode : S.Op → Word)

abbrev Job := (a : α) × Fin (width a)
def native (p : Job width) : Macro S (Fin 2) := (D p.1).code p.2 |>.rename (fun _=>0)
def template (p : Job width) : Template := Syntax.template opcode (native width D p)
def call (p : Job width) : MacroFile :=
  let m:=template width D opcode p
  ⟨⟨Given.inputName p.2.val,[atomName,atomName]⟩,m.body,m.result,
    by intro r hr a ha n hn;exact m.valid r hr a ha n hn,
    by intro n hn;exact m.result_valid n hn⟩
def output (p : Job width) := pair (Given.inputName p.2.val) (call width D opcode p).output

theorem single_input (p : Job width) : (call width D opcode p).env.args=[atomName,atomName] := rfl

theorem build (header : α → Word) (sized : Num header width)
    (generate : Prints (indexed header width) (Template.file ∘ template width D opcode)) :
    Prints header (fun a=>FoldFiles.frames ((List.finRange (width a)).map
      (fun j=>output width D opcode ⟨a,j⟩))) := by
  let src:=indexed header width
  have name : Prints src (fun p=>Given.inputName p.2.val) := (copy src).second.tag false
  have args : Prints src (fun _=>FoldFiles.frames [atomName,atomName]) := constant src _
  have environment : Prints src (fun p=>(call width D opcode p).env.file) := name.both args
  have request : Prints src (MacroFile.source ∘ call width D opcode) := environment.both generate
  have result:=request.then_ (FileNodes.instantiate.reindex (call width D opcode))
  have row:Prints src (fun p=>pair (output width D opcode p) []) :=
    (name.both result).both (constant src [])
  apply (ChoiceGrid.collect header width (fun a j=>pair (output width D opcode ⟨a,j⟩) []) sized row).congr
  intro a
  induction List.finRange (width a) with
  | nil=>rfl
  | cons j js ih=>
    simp only [List.flatMap_cons,List.map_cons,FoldFiles.frames]
    rw [ih]
    simp [Files.pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem decoder_value (p : Job width) (x : Fin (width p.1) → Bool) :
    (native width D p).value (fun _=>(D p.1).atom x)=T.bit (x p.2) := by
  rw [native,Macro.renamed_value]
  exact (D p.1).value x p.2

theorem decoder_legal (p : Job width) (x : Fin (width p.1) → Bool) :
    Legal (fun _=>(D p.1).atom x) (native width D p).body := by
  apply (rename_legal _ ((D p.1).code p.2).body _).2
  exact (D p.1).legal x p.2

/-- A publicly generated Boolean continuation is appended to the actual
decoder files. Its original input labels are exactly the decoder aliases. -/
theorem continuation (header : α → Word) (sized : Num header width)
    (generate : Prints (indexed header width) (Template.file ∘ template width D opcode))
    (gates : α → List Site) (given : Prints header
      (fun a=>FoldFiles.frames ((gates a).map Site.file))) :
    Prints header (fun a=>pair
      (FoldFiles.frames ((List.finRange (width a)).map (fun j=>output width D opcode ⟨a,j⟩)))
      (ProgramFile.output ⟨Syntax.library opcode T,gates a⟩)) := by
  have source : Prints header (fun a=>ProgramFile.source ⟨Syntax.library opcode T,gates a⟩) :=
    (constant header (Syntax.library opcode T).file).both given
  have tail_:=source.then_ (FileCompiler.compile.reindex (fun a=>⟨Syntax.library opcode T,gates a⟩))
  exact (build width D opcode header sized generate).both tail_

#print axioms build
#print axioms continuation
#print axioms decoder_value
end Paper7.GenericNative.AtomicFiles
