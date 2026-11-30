import Paper7.NormalBarrierSparseFullRecovery

/-! The stated small-promise shortcuts: zero witnesses require no
root call; at most one witness uses only modulus two; width zero
therefore needs one root and no bit-pin query. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseSmallAllowance
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages QuotientRecovery
open SparseFirstPass TruncatedNetwork OwnedLocals
attribute [local irreducible] Prints Computes
attribute [local irreducible] OwnedIsolation.rootVector ExtensionNetwork.Source.model

def trial (a:Input C):Ready C:=⟨⟨a.host,2,by decide⟩,a.hidden,a.privateBound,a.root⟩
def second (a:Input C):SparseSecondPass.Input C where
  original:=a
  prime:=2
  positive:=by decide
  main r:=decide (fold (OwnedIsolation.rootVector a.host.model 2) 2 r.val≠0)
def middle (a:Input C):Word:=pair (BestRowFile.record a.host.model 2).file a.source
def decoder (a:Input C):=DecodeFile.query a.host.model 2
def answer (a:Input C):=(decoder a).answer

theorem prepared (C:ℕ):Prints (Input.source (C:=C)) (Ready.source∘trial):=
  (copy Input.source).first.both (constant _ (tally 2))
theorem second_source (a:Input C):(second a).source=middle a:=rfl
theorem second_answer (a:Input C):(second a).answer=answer a:=by
  apply congrArg DecodeFile.Input.answer
  unfold SparseSecondPass.Input.decoder decoder DecodeFile.query
  rfl

theorem ordinary (C:ℕ):∃K,DensePacketRing.Timed (Input.source (C:=C)) answer (Input.gas K):=by
  obtain ⟨J,root⟩:=bucket_timed C
  obtain ⟨K,last⟩:=SparseSecondPass.ordinary C
  have fuel (a:Input C):0<a.gas (J+K):=Nat.mul_pos (Nat.succ_pos _)
    (D1Budget.positive (J+K) a.host.graph.s a.host.graph.delta)
  have initial:=DensePacketRing.Timed.pre (prepared C) (root.reindex trial)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive J a.host.graph.s a.host.graph.delta))
  have start:DensePacketRing.Timed (Input.source (C:=C)) middle (Input.gas (J+K)):=
    (initial.after (copy _).computes (fun a=>Nat.mul_pos (Nat.succ_pos _)
      (D1Budget.positive J a.host.graph.s a.host.graph.delta))).enlarge
      (fun a=>Nat.mul_le_mul_left _ (D1Budget.add_left J K a.host.graph.s a.host.graph.delta))
  have finish:DensePacketRing.Timed (middle (C:=C)) answer (Input.gas K):=by
    have run_:=last.reindex (second (C:=C))
    have src:(SparseSecondPass.Input.source∘second (C:=C))=middle:=funext second_source
    have out:(SparseSecondPass.Input.answer∘second (C:=C))=answer:=funext second_answer
    exact src ▸ out ▸ run_
  exact ⟨J+K,start.sequence (finish.enlarge
    (fun a=>Nat.mul_le_mul_left _ (D1Budget.add_right J K a.host.graph.s a.host.graph.delta))) fuel⟩

theorem correct (a:Input C) (W:Finset (Witness a.host.width)) (size:W.card≤1)
    (odd:∀A∈W,Odd (extensions a.host.model A).card) (no:∀A∉W,(extensions a.host.model A).card=0):
    (decoder a).count=W.card ∧ (decoder a).answers.toFinset=W.image DecodeFile.serialized ∧
    (decoder a).answers.Nodup:=by
  have one:=Finset.card_le_one.mp size
  exact DecodeFile.outputs a.host.model W odd no (by decide : 0<2) (fun A ha B hb _=>one A ha B hb)

theorem width_zero (a:Input C) (width:a.host.width=0) (W:Finset (Witness a.host.width)):
    W.card≤1:=by
  apply Finset.card_le_one.mpr
  intro A _ B _
  ext i
  have small:=i.isLt
  omega

def zeroWord:Word:=pair (tally 0) (FoldFiles.frames [])
theorem zero_machine (C:ℕ):Prints (Input.source (C:=C)) (fun _=>zeroWord):=constant _ zeroWord
theorem zero_original (a:Input C) (W:Finset (Witness a.host.width))
    (size:W.card≤a.sparsity) (allowance:a.sparsity=0):
    W=∅ ∧ W.card=0 ∧ W.image DecodeFile.serialized=∅:=by
  have zero:W.card=0:=by omega
  have empty:W=∅:=Finset.card_eq_zero.mp zero
  exact ⟨empty,zero,by rw [empty];rfl⟩

end Paper7.NormalBarrier.Isolation.SparseSmallAllowance
#print axioms Paper7.NormalBarrier.Isolation.SparseSmallAllowance.ordinary
#print axioms Paper7.NormalBarrier.Isolation.SparseSmallAllowance.correct
#print axioms Paper7.NormalBarrier.Isolation.SparseSmallAllowance.width_zero
#print axioms Paper7.NormalBarrier.Isolation.SparseSmallAllowance.zero_original
