import Paper7.NormalBarrierSparsePaidCalls
import Paper7.NormalBarrierPaidBatch

/-! The two real sparse file passes under unrestricted entry workspace.
All stored reply lengths come from the specified complete coefficient
words, independent of the local evaluator's time or space. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparsePaidPasses
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsActive.Storage CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery OwnedTemplateFiles SparseEntryCalls
attribute [local irreducible] Prints Computes

theorem first (C:ℕ) (T:SparseFirstPass.Input C→ℕ)
    (entries:EntryCost.TimeContract (firstInput (C:=C)) (T∘Sigma.fst)):
    ∃K,Paid (SparseFirstPass.Input.source (C:=C)) (fun a=>a.winning.file) (firstGas K T):=by
  obtain ⟨K,run_⟩:=SparsePaidCalls.first C T entries
  have fuel (a:SparseFirstPass.Input C):0<firstGas K T a:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.host.graph.s a.host.graph.delta)
  have short:=SparsePaidCalls.first_short C
  have framed:=run_.post ((copy _).first.both (constant _ [])) short (fun a=>fuel a.1)
  have framedShort:Small (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.source C a).length)
      (fun a=>(pair (a.1.row a.2) []).length):=short.pair (Small.const _ 0)
  have cnt:Num (SparseFirstPass.Input.prepared (C:=C)) SparseFirstPass.Input.n:=
    names_length (copy SparseFirstPass.Input.prepared).second
  have pos (a:SparseFirstPass.Input C):0<a.n:=by
    change 0<(2::candidates a.host.width a.sparsity).length;simp
  have gathered:=Paid.many SparseFirstPass.Input.n (fun a j=>pair (a.row j) []) cnt pos fuel framed framedShort
  have size:=Paid.batch_short SparseFirstPass.Input.n (fun a j=>pair (a.row j) []) cnt framedShort
  have all_:=gathered.congr_ SparseFirstPass.Input.all_rows
  have stored:Small (fun a:SparseFirstPass.Input C=>a.prepared.length) (fun a=>a.bestInput.source.length):=by
    obtain ⟨A,e,bound⟩:=size
    exact ⟨A,e,fun a=>(congrArg List.length a.all_rows).symm.le.trans (bound a)⟩
  have selected:=all_.post
    ((copy _).first.then_ (BestRowFile.ordinary.reindex SparseFirstPass.Input.bestInput)) stored fuel
  exact ⟨K,Paid.pre (SparseFirstPass.prepared C) selected fuel⟩

theorem second (C:ℕ) (T:SparseSecondPass.Input C→ℕ)
    (entries:EntryCost.TimeContract (secondInput (C:=C)) (T∘Sigma.fst)):
    ∃K,Paid (SparseSecondPass.Input.source (C:=C)) SparseSecondPass.Input.answer (secondGas K T):=by
  obtain ⟨K,run_⟩:=SparsePaidCalls.second C T entries
  have fuel (a:SparseSecondPass.Input C):0<secondGas K T a:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.original.host.graph.s a.original.host.graph.delta)
  have short:=SparsePaidCalls.second_short C
  have framed:=run_.post ((copy _).first.both (constant _ [])) short (fun a=>fuel a.1)
  have framedShort:Small (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.source C a).length)
      (fun a=>(pair (a.1.row a.2) []).length):=short.pair (Small.const _ 0)
  have cnt:Num (SparseSecondPass.Input.source (C:=C)) SparseSecondPass.Input.w:=
    OwnedTemplateFiles.count (fun a:SparseSecondPass.Input C=>OwnedTemplateFiles.Mark.file ∘ a.original.host.mark)
      (copy SparseSecondPass.Input.source).second.first.second.second
  have gathered:=Paid.many_all SparseSecondPass.Input.w (fun a j=>pair (a.row j) []) cnt fuel framed framedShort
  have size:=Paid.batch_short SparseSecondPass.Input.w (fun a j=>pair (a.row j) []) cnt framedShort
  have all_:=gathered.congr_ SparseSecondPass.Input.all_rows
  have stored:Small (fun a:SparseSecondPass.Input C=>a.source.length) (fun a=>(OwnedTemplateFiles.table a.row).length):=by
    obtain ⟨A,e,bound⟩:=size
    exact ⟨A,e,fun a=>(congrArg List.length a.all_rows).symm.le.trans (bound a)⟩
  exact ⟨K,all_.post (SparseSecondPass.finish C) stored fuel⟩

end Paper7.NormalBarrier.Isolation.SparsePaidPasses
#print axioms Paper7.NormalBarrier.Isolation.SparsePaidPasses.first
#print axioms Paper7.NormalBarrier.Isolation.SparsePaidPasses.second
