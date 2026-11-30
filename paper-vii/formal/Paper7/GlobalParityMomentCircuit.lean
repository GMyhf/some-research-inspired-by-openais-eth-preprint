import Paper7.GlobalParityMomentOriginal
import Paper7.CircuitLanguageExplicitVerifier

/-! The original verifier may itself be an explicit circuit file. One
ordinary polynomial verifier reads that file and exactly its n original
witness pins. The private witness width is independent of code length. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionFixedPhysicalMap CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
structure Explicit where
  n:ℕ
  t:ℕ
  program:Circuit (Fin n)
  positive:0<n
  ambiguity:2≤t
def Explicit.file (q:Explicit):=Files.pair (tally q.t) (ExplicitFile.word q.program)
def Explicit.task (q:Explicit):Task:=⟨Fields.word (ExplicitFile.word q.program),q.n,q.t,q.positive,q.ambiguity⟩
def Explicit.count (q:Explicit):=Fintype.card {w:Fin q.n→Bool//q.program.eval w=true}
theorem explicit_n:Prints (fun q:Explicit=>ExplicitFile.word q.program) (fun q=>tally q.n):=by
  let step:Plan 2:=many index true
  apply primitive _ _ (tagged source step);intro q
  let b:=ExplicitFile.word q.program;let v:=fun _:Fin 1=>b.length;let m:=memory b
  have hd:Has source v m (b.length+1) (Fields.unary q.n++Code.write q.program):=(Files.original b).raise (Nat.le_succ _)
  have read_:=read_unary hd (b.length+1) le_rfl (show 0+b.length<b.length+1 by omega) step
  have size:q.n≤b.length:=by simp [b,ExplicitFile.word,Fields.unary]
  exact read_.1.trans (many_ index true _ _ _ _ (by rw [index_value];omega))
theorem explicit_input:Prints Explicit.file (fun q=>q.task.file):=by
  have ctx:=copy Explicit.file
  have raw:Prints Explicit.file (fun q=>ExplicitFile.word q.program):=ctx.second
  have params:Prints Explicit.file (fun q=>tuple (![q.n,q.t])):=by
    apply tuple_written;intro j;fin_cases j;exact raw.then_ explicit_n;exact ctx.first
  apply (params.both raw).congr;intro q;change _=Files.pair _ (Fields.bits (Fields.word _));rw [Fields.bits_word];rfl
theorem explicit_count (V:Verifier) (fixed_:V.decider=ExplicitFile.checker true) (q:Explicit):
    mass V q.task=q.count:=by
  apply Fintype.card_congr;apply Equiv.subtypeEquivRight;intro w
  refine (V.accepts (Fields.word (ExplicitFile.word q.program)) w).symm.trans ?_
  rw [fixed_];exact ExplicitFile.exact q.program w
abbrev Sparse:={q:Explicit//q.count≤q.t}
theorem uniform_circuits:∃f:Probe→Input,∃bits:(q:Explicit)→Fin q.task.total→Bool,
    Computes Explicit.file (fun q=>NativeDfsBatch.collected (part f q.task) q.task.total) ∧
    (∀q:Explicit,(q.n≤q.task.m ∧ q.task.m<2*q.n) ∧ ∀j:Fin (2*q.t-1),∀a:Fin q.task.m,
      ∃!u:Fin q.task.total,(selected ⟨q.task,u⟩).j=j.val ∧ (selected ⟨q.task,u⟩).a=a) ∧
    (∀(q:Explicit) (u:Fin q.task.total),leastBit (f (selected ⟨q.task,u⟩)) (bits q u)) ∧
    Computes (fun q:Sparse=>Files.pair q.val.file (List.ofFn (bits q.val)))
      (fun q=>NativeJetBinaryPower.binary q.val.count):=by
  obtain ⟨V,verify⟩:=ExplicitFile.fixed_verifier true
  obtain ⟨f,pr,widths_,answers,de⟩:=original V
  let map_ (q:Sparse):Promised V:=⟨q.val.task,by rw [explicit_count V verify];exact q.property⟩
  refine ⟨f,fun q=>replyBit V q.task,explicit_input.computes.then_ (pr.reindex Explicit.task),fun q=>widths_ q.task,
    fun q u=>answers q.task u,?_⟩
  let resp:=fun q:Sparse=>Files.pair q.val.file (List.ofFn (replyBit V q.val.task))
  have raw:=copy resp
  have entry:Prints resp (fun q=>Files.pair q.val.task.file (List.ofFn (replyBit V q.val.task))):=
    (raw.first.then_ (explicit_input.reindex Subtype.val)).both raw.second
  exact (entry.computes.then_ (de.reindex map_)).congr (fun q=>congrArg NativeJetBinaryPower.binary (explicit_count V verify q.val))
#print axioms uniform_circuits
end Paper7.GlobalParityMoment
end
