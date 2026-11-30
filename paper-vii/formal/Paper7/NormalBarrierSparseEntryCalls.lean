import Paper7.NormalBarrierEntryCost
import Paper7.NormalBarrierSparsePricedPasses

/-! General ordinary weighted-entry implementations are connected to
the exact original first-pass and same-modulus pinned files. Each
contract quantifies over every port assignment of those very inputs. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.EntryCost
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Contract {α : Type} (input : α→TruncatedDirectory.Source) (charge : α→ℕ) : Prop :=
  ∃D:Decider,∃o:Fin D.k,∃B b:ℕ,∀a,(input a).problem.valid D o
    ((charge a+1)*(B*((input a).g.source.length+1)^b))
    (B*((input a).g.source.length+1)^b)

theorem Contract.run {α : Type} (C c : ℕ) (input : α→TruncatedDirectory.Source)
    (root : ∀a,History.RootBounds (input a).g C)
    (cap : ∀a,(input a).g.p≤c*((input a).g.s+1))
    (charge : α→ℕ) (entry : Contract input charge) :
    ∃K,DensePacketRing.Timed (fun a=>(input a).g.source)
      (fun a=>(input a).problem.answer)
      (fun a=>(charge a+1)*D1Budget.rounded K (input a).g.s (input a).g.delta) := by
  obtain ⟨D,o,B,b,go⟩:=entry
  exact ordinary C c input root cap charge D o B b go

end Paper7.NormalBarrier.EntryCost
namespace Paper7.NormalBarrier.Isolation.SparseEntryCalls
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open TruncatedNetwork
attribute [local irreducible] Prints Computes

def firstInput (a : SparseFirstPass.Item C):TruncatedDirectory.Source:=(SparseFirstPass.Item.ready a).native.input
def secondInput (a : SparseSecondPass.Item C):TruncatedDirectory.Source:=(SparseSecondPass.Item.pinned a).native.input
def firstGas (K:ℕ) (T:SparseFirstPass.Input C→ℕ) (a:SparseFirstPass.Input C):=
  (T a+1)*D1Budget.rounded K a.host.graph.s a.host.graph.delta
def secondGas (K:ℕ) (T:SparseSecondPass.Input C→ℕ) (a:SparseSecondPass.Input C):=
  (T a+1)*D1Budget.rounded K a.original.host.graph.s a.original.host.graph.delta

theorem first (C : ℕ) (T : SparseFirstPass.Input C→ℕ)
    (entries : EntryCost.Contract (firstInput (C:=C)) (T ∘ Sigma.fst)) :
    ∃K,DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C))
      (fun a=>a.winning.file) (firstGas K T) := by
  obtain ⟨K,root⟩:=entries.run C 1 firstInput
    (fun a=>(SparseFirstPass.Item.ready a).native.root)
    (fun a=>(SparseFirstPass.Item.ready a).native.cap) (T ∘ Sigma.fst)
  have fuel (a:SparseFirstPass.Input C):0<firstGas K T a:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.host.graph.s a.host.graph.delta)
  have prepared:=DensePacketRing.Timed.pre
    (Trial.prepared.reindex (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.ready a).trial))
    root (fun a=>fuel a.1)
  have coefficients:=prepared.congr_ (fun a=>(SparseFirstPass.Item.ready a).trial.answer)
  have buckets:=coefficients.after
    (bucket_return.reindex (fun a:SparseFirstPass.Item C=>(SparseFirstPass.Item.ready a).trial)).computes
    (fun a=>fuel a.1)
  have calls:DensePacketRing.Timed (SparseFirstPass.Item.source C)
      (fun a=>a.1.row a.2) (firstGas K T ∘ Sigma.fst):=
    DensePacketRing.Timed.pre (SparseFirstPass.Item.request C) buckets (fun a=>fuel a.1)
  exact ⟨K,SparseFirstPass.from_calls C (firstGas K T) fuel calls⟩

theorem second (C : ℕ) (T : SparseSecondPass.Input C→ℕ)
    (entries : EntryCost.Contract (secondInput (C:=C)) (T ∘ Sigma.fst)) :
    ∃K,DensePacketRing.Timed (SparseSecondPass.Input.source (C:=C)) SparseSecondPass.Input.answer
      (secondGas K T) := by
  obtain ⟨K,root⟩:=entries.run C 1 secondInput
    (fun a=>(SparseSecondPass.Item.pinned a).native.root)
    (fun a=>(SparseSecondPass.Item.pinned a).native.cap) (T ∘ Sigma.fst)
  have fuel (a:SparseSecondPass.Input C):0<secondGas K T a:=
    Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.original.host.graph.s a.original.host.graph.delta)
  have prepared:=DensePacketRing.Timed.pre
    (Pin.prepared.reindex (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.pinned a).pin))
    root (fun a=>fuel a.1)
  have coefficients:=prepared.congr_ (fun a=>(SparseSecondPass.Item.pinned a).pin.answer)
  have buckets:=coefficients.after
    (pinned_bucket_return.reindex (fun a:SparseSecondPass.Item C=>(SparseSecondPass.Item.pinned a).pin)).computes
    (fun a=>fuel a.1)
  have calls:DensePacketRing.Timed (SparseSecondPass.Item.source C)
      (fun a=>a.1.row a.2) (secondGas K T ∘ Sigma.fst):=
    DensePacketRing.Timed.pre (SparseSecondPass.Item.request C) buckets (fun a=>fuel a.1)
  exact ⟨K,SparseSecondPass.from_calls C (secondGas K T) fuel calls⟩

end Paper7.NormalBarrier.Isolation.SparseEntryCalls
#print axioms Paper7.NormalBarrier.Isolation.SparseEntryCalls.first
#print axioms Paper7.NormalBarrier.Isolation.SparseEntryCalls.second
