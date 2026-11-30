import Paper7.GenericNativeFileRefs

/-! Complete native macro files are physically instantiated without
examining private data. Primitive descriptors are copied verbatim.
Only public wire names are substituted; output wire declarations are
structural aliases and introduce no additional native primitive. -/
noncomputable section
namespace Paper7.GenericNative.FileNodes
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NormalBarrier.QuotientRecovery FileRefs
attribute [local irreducible] Prints Computes

structure Node where
  name : Word
  opcode : Word
  refs : List Ref
def Node.file (r : Node) := pair r.name (pair r.opcode (FoldFiles.frames (r.refs.map Ref.code)))

structure Task where
  env : Env
  node : Node
  valid : ∀r∈node.refs,∀n,r=.input n→n<env.args.length
def Task.source (p : Task) := pair p.env.file p.node.file
def Task.batch (p : Task) : Batch := ⟨p.env,p.node.refs,p.valid⟩
def Task.output (p : Task) := pair (pair p.env.scope p.node.name)
  (pair p.node.opcode p.batch.output)

theorem node : Prints Task.source Task.output := by
  let s:=copy Task.source
  have request : Prints Task.source (Batch.source ∘ Task.batch) := s.first.both s.second.second.second
  have refs_:=request.then_ (FileRefs.refs.reindex Task.batch)
  exact (s.first.first.both s.second.first).both (s.second.second.first.both refs_)

structure MacroFile where
  env : Env
  body : List Node
  result : Ref
  valid : ∀r∈body,∀a∈r.refs,∀n,a=.input n→n<env.args.length
  result_valid : ∀n,result=.input n→n<env.args.length
def MacroFile.task (p : FileMap.At MacroFile.body) : Task :=
  ⟨p.1.env,p.1.body[p.2],p.1.valid _ (List.getElem_mem _)⟩
def MacroFile.resultTask (p : MacroFile) : FileRefs.Task := ⟨p.env,p.result,p.result_valid⟩
def MacroFile.source (p : MacroFile) :=
  pair p.env.file (pair (FoldFiles.frames (p.body.map Node.file)) p.result.code)
def MacroFile.rows (p : MacroFile) := FoldFiles.frames
  ((List.finRange p.body.length).map (fun j=>(MacroFile.task ⟨p,j⟩).output))
def MacroFile.output (p : MacroFile) := pair p.rows p.resultTask.out

theorem instantiate : Prints MacroFile.source MacroFile.output := by
  let s:=copy MacroFile.source
  have bodySource : Prints MacroFile.source (FileMap.source (Env.file ∘ MacroFile.env)
      MacroFile.body Node.file) := s.first.both s.second.first
  have one : Prints (FileMap.request (Env.file ∘ MacroFile.env) MacroFile.body Node.file)
      (Task.output ∘ MacroFile.task) := node.reindex MacroFile.task
  have rows:=bodySource.then_ (FileMap.map_file _ _ _ _ one)
  have resultSource : Prints MacroFile.source (FileRefs.Task.source ∘ MacroFile.resultTask) :=
    s.first.both s.second.second
  have result:=resultSource.then_ (FileRefs.run.reindex MacroFile.resultTask)
  exact rows.both result

theorem physical_charge :
    ∃C e : ℕ,∀p,(MacroFile.output p).length≤C*((MacroFile.source p).length+1)^e := instantiate.size_bound

#print axioms instantiate
#print axioms physical_charge
end Paper7.GenericNative.FileNodes
