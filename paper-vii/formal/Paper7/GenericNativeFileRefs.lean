import Paper7.GenericNativeFileMap

/-! Native macro references have public names. An input reference is
replaced by the already present caller wire; a local reference receives
the caller's namespace. This is ordinary physical string processing,
including the actual scan of the caller's argument table. -/
noncomputable section
namespace Paper7.GenericNative.FileRefs
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes

inductive Ref where
  | input : ℕ → Ref
  | local_ : Word → Ref

def Ref.tag : Ref → Bool
  | .input _=>false
  | .local_ _=>true
def Ref.payload : Ref → Word
  | .input n=>tally n
  | .local_ x=>x
def Ref.code (r : Ref) := pair [r.tag] r.payload

structure Env where
  scope : Word
  args : List Word
def Env.file (e : Env) := pair e.scope (FoldFiles.frames e.args)

structure Task where
  env : Env
  ref : Ref
  valid : ∀n,ref=.input n→n<env.args.length
def Task.source (t : Task) := pair t.env.file t.ref.code
def Task.out (t : Task) : Word := match t.ref with
  | .input n=>(t.env.args[n]?).getD []
  | .local_ n=>pair t.env.scope n

structure External where
  env : Env
  index : Fin env.args.length
def External.task (e : External) : Task :=
  ⟨e.env,.input e.index.val,by intro n h;cases h;exact e.index.isLt⟩

structure Internal where
  env : Env
  name : Word
def Internal.task (e : Internal) : Task := ⟨e.env,.local_ e.name,by intro n h;cases h⟩

theorem external : Prints (Task.source ∘ External.task) (Task.out ∘ External.task) := by
  let s:=Task.source ∘ External.task
  have rows : Prints s (fun e=>FoldFiles.frames e.env.args) := (copy s).first.second
  have index : Num s (fun e=>e.index.val) := (copy s).second.second
  apply (item rows External.index index).congr
  intro e
  simp [Task.out,External.task,e.index.isLt]

theorem internal : Prints (Task.source ∘ Internal.task) (Task.out ∘ Internal.task) := by
  let s:=Task.source ∘ Internal.task
  exact (copy s).first.first.both (copy s).second.second

theorem run : Prints Task.source Task.out := by
  have flag : Flag Task.source (fun t=>t.ref.tag) := (copy Task.source).second.first
  apply Capped.totalize
  apply Computes.partition Task.source Task.out (fun t=>t.ref.tag) flag
    External.task Internal.task external.computes internal.computes
  intro t
  rcases t with ⟨e,r,h⟩
  cases r with
  | input n => exact Or.inl ⟨⟨e,⟨n,h n rfl⟩⟩,rfl,rfl⟩
  | local_ n => exact Or.inr ⟨⟨e,n⟩,rfl,rfl⟩

structure Batch where
  env : Env
  refs : List Ref
  valid : ∀r∈refs,∀n,r=.input n→n<env.args.length
def Batch.task (p : FileMap.At Batch.refs) : Task :=
  ⟨p.1.env,p.1.refs[p.2],p.1.valid _ (List.getElem_mem _)⟩
def Batch.source (p : Batch) := pair p.env.file (FoldFiles.frames (p.refs.map Ref.code))
def Batch.output (p : Batch) := FoldFiles.frames ((List.finRange p.refs.length).map
  (fun j=>(Batch.task ⟨p,j⟩).out))

theorem refs : Prints Batch.source Batch.output := by
  have step : Prints (FileMap.request (Env.file ∘ Batch.env) Batch.refs Ref.code)
      (Task.out ∘ Batch.task) := run.reindex Batch.task
  exact FileMap.map_file (Env.file ∘ Batch.env) Batch.refs Ref.code _ step

#print axioms run
#print axioms refs
end Paper7.GenericNative.FileRefs
