import Paper7.NormalBarrierExtensionRepeated
import Paper7.NormalBarrierEmptySourceFile
/-! The same three fair tapes can be used verbatim for an edgeless source.
Only positive scheduling bounds are added to the serialized public graph. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle OwnedTemplateFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints

theorem Source.unit_block (a:Source):a.unitHost.blockSize=a.blockSize:=by
  change a.width*Sampling.drawBudget a.width*((FieldParameters.degree (max 1 a.graph.s) a.width-1)+1)=
    a.width*Sampling.drawBudget a.width*((FieldParameters.degree a.graph.s a.width-1)+1)
  rw [unit_degree]
structure ZeroEdge where
  host:Source
  bare:host.graph.E=0
  hidden:ℕ
  feasible:∀i,host.hidden i≤hidden
  bits:Fin 3→host.Raw
def ZeroEdge.block (a:ZeroEdge) (b:a.host.Raw):a.host.unitHost.Raw:=fun j=>b (Fin.cast a.host.unit_block j)
def ZeroEdge.trial (a:ZeroEdge):Three 1:=⟨a.host.unitHost,fun j=>a.block (a.bits j),a.hidden,a.feasible,a.host.edgeless a.bare⟩
theorem ZeroEdge.bytes (a:ZeroEdge) (j:Fin 3):(a.trial.rows j)=List.ofFn (a.bits j):=by
  unfold Three.rows;change List.ofFn (fun u=>a.bits j (Fin.cast a.host.unit_block u))=List.ofFn (a.bits j)
  exact (List.ofFn_congr a.host.unit_block.symm (a.bits j)).symm
def ZeroEdge.raw (a:ZeroEdge):Word:=pair a.host.raw (table (fun j=>List.ofFn (a.bits j)))
theorem ZeroEdge.prepared:Prints ZeroEdge.raw (Three.cold∘ZeroEdge.trial):=by
  let p:=copy ZeroEdge.raw
  apply ((p.first.then_ (Source.unit_file.reindex ZeroEdge.host)).both p.second).congr
  intro a;change pair a.host.unitHost.raw (table (fun j=>List.ofFn (a.bits j)))=pair a.host.unitHost.raw (table a.trial.rows)
  exact congrArg (fun f=>pair a.host.unitHost.raw (table f)) (funext (fun j=>(a.bytes j).symm))
theorem ZeroEdge.machine:∃K:ℕ,DensePacketRing.Timed ZeroEdge.raw (Three.out∘ZeroEdge.trial) (Three.gas K∘ZeroEdge.trial):=by
  obtain ⟨K,real_,_⟩:=Three.actual 1
  exact ⟨K,DensePacketRing.Timed.pre ZeroEdge.prepared (real_.reindex ZeroEdge.trial)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive ..))⟩
theorem ZeroEdge.empty (a:ZeroEdge) (no:∀A,(OwnedLocals.extensions a.host.model A).card=0):a.trial.out=[false]:=
  a.trial.one_sided no
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.ZeroEdge.machine
