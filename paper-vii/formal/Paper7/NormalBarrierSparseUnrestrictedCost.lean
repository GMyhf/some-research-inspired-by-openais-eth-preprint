import Paper7.NormalBarrierSparsePaidPasses
import Paper7.NormalBarrierSparseFullRecovery

/-! Original NB3c time bound with no polynomial entry-space premise.
Every local computation is an actual full-word ordinary return; the
first and pinned phases are composed at their actual chosen modulus. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseUnrestrictedCost
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SparseRecovery SparseEntryCalls OwnedLocals
attribute [local irreducible] Prints Computes
attribute [local irreducible] BestRowFile.winning OwnedIsolation.rootVector ExtensionNetwork.Source.model

structure Entries (C:ℕ) where
  firstCost:SparseFirstPass.Input C→ℕ
  secondCost:SparseSecondPass.Input C→ℕ
  first:EntryCost.TimeContract (firstInput (C:=C)) (firstCost∘Sigma.fst)
  second:EntryCost.TimeContract (secondInput (C:=C)) (secondCost∘Sigma.fst)
def Entries.charge (engine:Entries C) (a:Input C):=
  max (engine.firstCost a) (engine.secondCost (SparseRecovery.second a))
def Entries.gas (engine:Entries C) (K:ℕ) (a:Input C):=
  (engine.charge a+1)*D1Budget.rounded K a.host.graph.s a.host.graph.delta

theorem ordinary (C:ℕ) (engine:Entries C):∃K,
    Paid (SparseFirstPass.Input.source (C:=C)) SparseRecovery.answer (engine.gas K):=by
  obtain ⟨J,first⟩:=SparsePaidPasses.first C engine.firstCost engine.first
  obtain ⟨K,last⟩:=SparsePaidPasses.second C engine.secondCost engine.second
  obtain ⟨_L,concrete⟩:=SparseFirstPass.ordinary C
  have short:=concrete.short_
  have fuel (a:Input C):0<engine.gas (J+K) a:=Nat.mul_pos (Nat.succ_pos _)
    (D1Budget.positive (J+K) a.host.graph.s a.host.graph.delta)
  have start:Paid (SparseFirstPass.Input.source (C:=C)) middle (engine.gas (J+K)):=
    (first.post (copy _) short (fun a=>Nat.mul_pos (Nat.succ_pos _)
      (D1Budget.positive J a.host.graph.s a.host.graph.delta))).enlarge
      (fun a=>Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_left ..) 1)
        (D1Budget.add_left J K a.host.graph.s a.host.graph.delta))
  have finish:Paid (middle (C:=C)) SparseRecovery.answer
      (fun a=>secondGas K engine.secondCost (SparseRecovery.second a)):=by
    have run_:=last.reindex (SparseRecovery.second (C:=C))
    have src:(SparseSecondPass.Input.source∘SparseRecovery.second (C:=C))=middle:=funext second_source
    have out:(SparseSecondPass.Input.answer∘SparseRecovery.second (C:=C))=SparseRecovery.answer:=funext second_answer
    exact src ▸ out ▸ run_
  have bound (a:Input C):secondGas K engine.secondCost (SparseRecovery.second a)≤engine.gas (J+K) a:=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_right ..) 1)
      (D1Budget.add_right J K a.host.graph.s a.host.graph.delta)
  have stored:Small (fun a:Input C=>a.source.length) (fun a=>(middle a).length):=
    short.pair (Small.same _)
  exact ⟨J+K,start.sequence (finish.enlarge bound) stored fuel⟩

theorem complete (C:ℕ) (engine:Entries C):∃K,
    Paid (SparseFirstPass.Input.source (C:=C)) SparseRecovery.answer (engine.gas K) ∧
    ∀(a:Input C) (W:Finset (Witness a.host.width)),W.card≤a.sparsity→
      (∀A∈W,Odd (extensions a.host.model A).card)→(∀A∉W,(extensions a.host.model A).card=0)→
      (decoder a).count=W.card ∧ (decoder a).answers.toFinset=W.image DecodeFile.serialized ∧
      (decoder a).answers.Nodup ∧ (decoder a).answers.length=W.card:=by
  obtain ⟨K,run_⟩:=ordinary C engine
  exact ⟨K,run_,SparseRecovery.correct⟩

end Paper7.NormalBarrier.Isolation.SparseUnrestrictedCost
#print axioms Paper7.NormalBarrier.Isolation.SparseUnrestrictedCost.complete
