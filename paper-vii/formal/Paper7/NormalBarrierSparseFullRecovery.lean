import Paper7.NormalBarrierSparseSecondPass
import Paper7.NormalBarrierWinnerFacts
import Paper7.NormalBarrierD1Combine

/-! Complete ordinary deterministic sparse recovery from the original
Boolean DAG and owner file. Every original bit is pinned at the actual
winning modulus, and the physical count/list return is exact. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseRecovery
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open SparseFirstPass OwnedLocals
open scoped Classical
attribute [local irreducible] Prints Computes
attribute [local irreducible] BestRowFile.winning OwnedIsolation.rootVector ExtensionNetwork.Source.model

abbrev Input (C : ℕ):=SparseFirstPass.Input C
def second (a : Input C):SparseSecondPass.Input C where
  original:=a
  prime:=a.winning.p
  positive:=BestRowFile.winning_positive a.host.model a.sparsity
  main r:=decide (fold (OwnedIsolation.rootVector a.host.model a.winning.p) a.winning.p r.val≠0)
def middle (a : Input C):Word:=pair a.winning.file a.source
def decoder (a : Input C):=DecodeFile.query a.host.model a.winning.p
def answer (a : Input C):Word:=(decoder a).answer

theorem second_source (a : Input C):(second a).source=middle a := by
  have same:=congrArg BestRowFile.Record.file (BestRowFile.winning_origin a.host.model a.sparsity).2
  change pair (BestRowFile.record a.host.model a.winning.p).file a.source=pair a.winning.file a.source
  exact congrArg (fun bits:Word=>pair bits a.source) same.symm

theorem second_decoder (a : Input C):(second a).decoder=decoder a:=by
  unfold SparseSecondPass.Input.decoder decoder DecodeFile.query
  rfl
theorem second_answer (a : Input C):(second a).answer=answer a:=
  congrArg DecodeFile.Input.answer (second_decoder a)
theorem second_gas (K:ℕ) (a:Input C):(second a).gas K=a.gas K:=rfl

theorem ordinary (C : ℕ):∃K,DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) answer (SparseFirstPass.Input.gas K) := by
  obtain ⟨J,first⟩:=SparseFirstPass.ordinary C
  obtain ⟨K,last⟩:=SparseSecondPass.ordinary C
  have fuel (a:Input C):0<a.gas (J+K):=Nat.mul_pos (Nat.succ_pos _)
    (D1Budget.positive (J+K) a.host.graph.s a.host.graph.delta)
  have start:DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) middle (SparseFirstPass.Input.gas (J+K)):=
    (first.after (copy _).computes (fun a=>Nat.mul_pos (Nat.succ_pos _)
      (D1Budget.positive J a.host.graph.s a.host.graph.delta))).enlarge
      (fun a=>Nat.mul_le_mul_left _ (D1Budget.add_left J K a.host.graph.s a.host.graph.delta))
  have finish:DensePacketRing.Timed (middle (C:=C)) answer (SparseFirstPass.Input.gas K):=by
    have run_:=last.reindex (second (C:=C))
    have src:(SparseSecondPass.Input.source ∘ second (C:=C))=middle:=funext second_source
    have out:(SparseSecondPass.Input.answer ∘ second (C:=C))=answer:=funext second_answer
    have gas:(SparseSecondPass.Input.gas K ∘ second (C:=C))=SparseFirstPass.Input.gas K:=funext (second_gas K)
    exact src ▸ out ▸ gas ▸ run_
  exact ⟨J+K,start.sequence (finish.enlarge
    (fun a=>Nat.mul_le_mul_left _ (D1Budget.add_right J K a.host.graph.s a.host.graph.delta))) fuel⟩

def queryCount (a : Input C):=a.primes.length+a.host.width
def maxJet (a : Input C):=1+a.host.width*cap (a.host.width*a.sparsity.choose 2+1)

theorem queries (a : Input C):queryCount a≤cap (a.host.width*a.sparsity.choose 2+1)+2+a.host.width := by
  have size:=candidates_size a.host.width a.sparsity
  change (2::candidates a.host.width a.sparsity).length+a.host.width≤_
  simp only [List.length_cons]
  omega

theorem chosen_jet (a : Input C):width a.host.width a.winning.p≤maxJet a := by
  have small: a.winning.p≤cap (a.host.width*a.sparsity.choose 2+1):=
    (BestRowFile.candidate_allowed a.host.width a.sparsity (BestRowFile.winning_origin a.host.model a.sparsity).1).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans small)) 1

theorem correct (a : Input C) (W : Finset (Witness a.host.width)) (size:W.card≤a.sparsity)
    (odd:∀A∈W,Odd (extensions a.host.model A).card) (no:∀A∉W,(extensions a.host.model A).card=0):
    (decoder a).count=W.card ∧ (decoder a).answers.toFinset=W.image DecodeFile.serialized ∧
      (decoder a).answers.Nodup ∧ (decoder a).answers.length=W.card := by
  have win:=BestRowFile.winning_ok a.host.model W a.sparsity size odd no
  have output:=DecodeFile.outputs a.host.model W odd no win.1 win.2.2.2.2
  exact ⟨output.1,output.2.1,output.2.2,(decoder a).size.trans output.1⟩

theorem complete (C : ℕ):∃K,
    DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) answer (SparseFirstPass.Input.gas K) ∧
    ∀(a:Input C) (W:Finset (Witness a.host.width)), W.card≤a.sparsity→
      (∀A∈W,Odd (extensions a.host.model A).card)→(∀A∉W,(extensions a.host.model A).card=0)→
      (decoder a).count=W.card ∧ (decoder a).answers.toFinset=W.image DecodeFile.serialized ∧
      (decoder a).answers.Nodup ∧ queryCount a≤cap (a.host.width*a.sparsity.choose 2+1)+2+a.host.width := by
  obtain ⟨K,run_⟩:=ordinary C
  refine ⟨K,run_,fun a W size odd no=>?_⟩
  have ok:=correct a W size odd no
  exact ⟨ok.1,ok.2.1,ok.2.2.1,queries a⟩

end Paper7.NormalBarrier.Isolation.SparseRecovery
#print axioms Paper7.NormalBarrier.Isolation.SparseRecovery.complete
