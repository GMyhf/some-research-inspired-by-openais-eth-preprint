import Paper7.GenericNativeSyntax

/-! The source is the given Boolean DAG, with explicit public names and
all original shared references. The target file contains the actual
primitive instructions of the native macro library. No private input
or evaluation of the given circuit is used by the compiler. -/
noncomputable section
namespace Paper7.GenericNative.Given
open SharedCircuit NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery
open FileCompiler
attribute [local irreducible] Prints Computes

def inputName (i : ℕ) : Word := false::tally i
def gateName (i : ℕ) : Word := true::tally i

def site {w n : ℕ} : BoolGate (Fin w) n → Site
  | .input i=>⟨gateName n,false,false,inputName i.val,inputName i.val⟩
  | .constant false=>⟨gateName n,false,true,[],[]⟩
  | .constant true=>⟨gateName n,true,false,[],[]⟩
  | .nand i j=>⟨gateName n,true,true,gateName (n-1-i.val),gateName (n-1-j.val)⟩

def sites {w : ℕ} : {n : ℕ} → Program (BoolGate (Fin w)) n → List Site
  | _,.empty=>[]
  | _,.push p g=>sites p++[site g]

theorem names {w n : ℕ} (p : Program (BoolGate (Fin w)) n) :
    (sites p).map Site.name=(List.range n).map gateName := by
  induction p with
  | empty=>rfl
  | push p g ih=>
    rw [sites,List.map_append,ih,List.range_succ,List.map_append]
    cases g with
    | input i=>rfl
    | constant b=>cases b <;>rfl
    | nand i j=>rfl

theorem gate_injective : Function.Injective gateName := by
  intro i j h
  have len:=congrArg List.length h
  simp only [gateName,tally,List.length_cons,List.length_replicate] at len
  omega

theorem input_injective : Function.Injective inputName := by
  intro i j h
  have len:=congrArg List.length h
  simp only [inputName,tally,List.length_cons,List.length_replicate] at len
  omega

theorem source_names_unique {w n : ℕ} (p : Program (BoolGate (Fin w)) n) :
    ((sites p).map Site.name).Nodup := by
  rw [names]
  exact (List.nodup_range (n:=n)).map gate_injective

theorem old_references {w n : ℕ} (i j : Fin n) :
    (site (BoolGate.nand (I:=Fin w) i j)).left=gateName (n-1-i.val) ∧
    (site (BoolGate.nand (I:=Fin w) i j)).right=gateName (n-1-j.val) ∧
    n-1-i.val<n ∧ n-1-j.val<n := ⟨rfl,rfl,by omega,by omega⟩

structure Circuit where
  width : ℕ
  size : ℕ
  body : Program (BoolGate (Fin width)) size

def source (c : Circuit) : Word := FoldFiles.frames ((sites c.body).map Site.file)

def task {S : Signature} (opcode : S.Op → Word) (T : Truth S) (c : Circuit) : ProgramFile :=
  ⟨Syntax.library opcode T,sites c.body⟩

def target {S : Signature} (opcode : S.Op → Word) (T : Truth S) (c : Circuit) : Word :=
  ProgramFile.output (task opcode T c)

theorem generated {S : Signature} (opcode : S.Op → Word) (T : Truth S) :
    Prints source (target opcode T) := by
  have prefix_ : Prints source (ProgramFile.source ∘ task opcode T) :=
    (constant source (Syntax.library opcode T).file).both (copy source)
  exact prefix_.then_ (FileCompiler.compile.reindex (task opcode T))

theorem original {S : Signature} (opcode : S.Op → Word) (T : Truth S) :
    Prints source (target opcode T) ∧
    ∀c : Circuit,(T.compile c.body).size≤c.size*T.limit ∧
      (∀x,Legal (T.bit ∘ x) (T.compile c.body).body ∧
        (T.compile c.body).values (T.bit ∘ x)=T.bit ∘ c.body.run (BoolGate.interpret x)) ∧
      ((sites c.body).map Site.name).Nodup :=
  ⟨generated opcode T,fun c=>⟨T.compiled_size c.body,
    fun x=>⟨T.compiled_legal c.body x,T.compiled_values c.body x⟩,source_names_unique c.body⟩⟩

/-- A width-dependent library must itself be publicly generated. The
one fixed compiler then works for all widths, types and given DAGs. -/
theorem family {α : Type} (header : α → Word) (lib : α → Library)
    (gates : α → List Site) (generated_ : Prints header (Library.file ∘ lib)) :
    Prints (fun a=>pair (header a) (FoldFiles.frames ((gates a).map Site.file)))
      (fun a=>ProgramFile.output ⟨lib a,gates a⟩) := by
  let src:=fun a=>pair (header a) (FoldFiles.frames ((gates a).map Site.file))
  have prepare : Prints src (fun a=>ProgramFile.source ⟨lib a,gates a⟩) :=
    ((copy src).first.then_ generated_).both (copy src).second
  exact prepare.then_ (FileCompiler.compile.reindex (fun a=>⟨lib a,gates a⟩))

#print axioms original
#print axioms family
end Paper7.GenericNative.Given
