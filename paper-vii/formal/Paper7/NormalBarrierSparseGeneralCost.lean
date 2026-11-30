import Paper7.NormalBarrierSparseEntryCalls
import Paper7.NormalBarrierSparseFullRecovery

/-! Original NB3c with a general paid weighted-entry implementation.
The two phases may have different uniform entry programs and costs;
T_ent is their maximum on the actual selected second-pass modulus. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseGeneralCost
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SparseRecovery SparseEntryCalls OwnedLocals
attribute [local irreducible] Prints Computes
attribute [local irreducible] BestRowFile.winning OwnedIsolation.rootVector ExtensionNetwork.Source.model

structure Entries (C:ℕ) where
  firstCost : SparseFirstPass.Input C→ℕ
  secondCost : SparseSecondPass.Input C→ℕ
  first : EntryCost.Contract (firstInput (C:=C)) (firstCost ∘ Sigma.fst)
  second : EntryCost.Contract (secondInput (C:=C)) (secondCost ∘ Sigma.fst)

def Entries.charge (engine:Entries C) (a:Input C):=max (engine.firstCost a) (engine.secondCost (SparseRecovery.second a))
def Entries.gas (engine:Entries C) (K:ℕ) (a:Input C):=
  (engine.charge a+1)*D1Budget.rounded K a.host.graph.s a.host.graph.delta

theorem ordinary (C:ℕ) (engine:Entries C):∃K,
    DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) SparseRecovery.answer (engine.gas K) := by
  obtain ⟨J,first⟩:=SparseEntryCalls.first C engine.firstCost engine.first
  obtain ⟨K,last⟩:=SparseEntryCalls.second C engine.secondCost engine.second
  have fuel (a:Input C):0<engine.gas (J+K) a:=Nat.mul_pos (Nat.succ_pos _)
    (D1Budget.positive (J+K) a.host.graph.s a.host.graph.delta)
  have start:DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) middle (engine.gas (J+K)):=
    (first.after (copy _).computes (fun a=>Nat.mul_pos (Nat.succ_pos _)
      (D1Budget.positive J a.host.graph.s a.host.graph.delta))).enlarge
      (fun a=>Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_left ..) 1)
        (D1Budget.add_left J K a.host.graph.s a.host.graph.delta))
  have finish:DensePacketRing.Timed (middle (C:=C)) SparseRecovery.answer
      (fun a=>secondGas K engine.secondCost (SparseRecovery.second a)):=by
    have run_:=last.reindex (SparseRecovery.second (C:=C))
    have src:(SparseSecondPass.Input.source ∘ SparseRecovery.second (C:=C))=middle:=funext second_source
    have out:(SparseSecondPass.Input.answer ∘ SparseRecovery.second (C:=C))=SparseRecovery.answer:=funext second_answer
    exact src ▸ out ▸ run_
  have bound (a:Input C):secondGas K engine.secondCost (SparseRecovery.second a)≤engine.gas (J+K) a:=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_right ..) 1)
      (D1Budget.add_right J K a.host.graph.s a.host.graph.delta)
  exact ⟨J+K,start.sequence (finish.enlarge bound) fuel⟩

theorem complete (C:ℕ) (engine:Entries C):∃K,
    DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C)) SparseRecovery.answer (engine.gas K) ∧
    ∀(a:Input C) (W:Finset (Witness a.host.width)),W.card≤a.sparsity→
      (∀A∈W,Odd (extensions a.host.model A).card)→(∀A∉W,(extensions a.host.model A).card=0)→
      (decoder a).count=W.card ∧ (decoder a).answers.toFinset=W.image DecodeFile.serialized ∧
      (decoder a).answers.Nodup ∧ (decoder a).answers.length=W.card := by
  obtain ⟨K,run_⟩:=ordinary C engine
  exact ⟨K,run_,SparseRecovery.correct⟩

end Paper7.NormalBarrier.Isolation.SparseGeneralCost
#print axioms Paper7.NormalBarrier.Isolation.SparseGeneralCost.complete
