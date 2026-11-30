import Paper7.NormalBarrierRecordPhysical

/-! A globally presented site evaluator, proved private on its actual
incidences, becomes a literal port-indexed table by restriction.
The same extension is used in the working ring and in the natural
Boolean lift. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {E V I:Type} [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] [DecidableEq I]
variable (G:Geometry E V I)

def Private {R:Type} (A:V→(I→Bool)→(E→Bool)→R) :=
  ∀v z z' x x',(∀i,G.owner i=v→z i=z' i)→(∀e,G.first e=v ∨ G.last e=v→x e=x' e)→A v z x=A v z' x'

def portTable {R:Type} (A:V→(I→Bool)→(E→Bool)→R) : Table G (fun _=>Bool) R :=
  fun v z x=>A v (fun i=>if h:G.owner i=v then z ⟨i,h⟩ else false)
    (fun e=>if h:G.first e=v ∨ G.last e=v then x ⟨e,h⟩ else false)

omit [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq I] in
theorem port_actual {R:Type} (A:V→(I→Bool)→(E→Bool)→R) (privateA:Private G A) (v:V) (z:I→Bool) (x:E→Bool) :
    portTable G A v (fun i=>z i.val) (fun e=>x e.val)=A v z x :=
  privateA v _ z _ x (fun i h=>by simp [h]) (fun e h=>by simp [h])

omit [Fintype I] [DecidableEq I] in
theorem port_contraction {R:Type} [CommSemiring R] (A:V→(I→Bool)→(E→Bool)→R) (privateA:Private G A) (z:I→Bool) :
    contract G (fun _=>Bool) (portTable G A) z=∑x:E→Bool,∏v,A v z x := by
  simp only [contract,port_actual G A privateA]

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.port_contraction
