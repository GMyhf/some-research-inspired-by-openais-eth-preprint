import Paper7.NormalBarrierAcceptLaw
import Paper7.FinitePrecisionOrdinaryMenu

/-! A fixed ordinary occurrence network for a pinned vertex-cover
formula. A private input changes the sign of exactly its one unit
clause. The assignment of every occurrence wire is determined by the
pins, with its positive edge clauses checked on the original graph. -/

noncomputable section
namespace Paper7.NormalBarrier.PinnedHost
open DNNF Crossing Records
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I)

abbrev Edge := ↥(graphEdges G)
abbrev Wire := I ⊕ (Edge G × Bool)
abbrev Site := I ⊕ (I ⊕ Edge G)

def endpoint (e:Edge G) (b:Bool) := if b then e.val.2 else e.val.1

def varAt : Wire G→I := Sum.elim id (fun p=>endpoint G p.1 p.2)
def clauseAt : Wire G→I⊕Edge G := Sum.elim Sum.inl (fun p=>Sum.inr p.1)

def own (q:Wire G×Bool) : Site G := if q.2 then Sum.inr (clauseAt G q.1) else Sum.inl (varAt G q.1)

abbrev Port (v:Site G) := {p:Wire G×Bool // own G p=v}

def pinCopy (i:I) : Port G (.inl i) := ⟨(.inl i,false),rfl⟩
def unitCopy (i:I) : Port G (.inr (.inl i)) := ⟨(.inl i,true),rfl⟩
def edgeCopy (e:Edge G) (b:Bool) : Port G (.inr (.inr e)) := ⟨(.inr (e,b),true),rfl⟩

def condition (z:I→Bool) : (v:Site G)→(Port G v→Bool)→Prop
  | .inl i,x => ∀q,x q=x (pinCopy G i)
  | .inr (.inl i),x => x (unitCopy G i)=z i
  | .inr (.inr e),x => x (edgeCopy G e false)=true ∨ x (edgeCopy G e true)=true

def table (R:Type) [Zero R] [One R] (z:I→Bool) : OrdinaryMenu.Tensors (own G) R :=
  fun v x=>if condition G z v x then 1 else 0

def canonical (z:I→Bool) : Wire G→Bool := fun w=>z (varAt G w)

theorem variable_owner {i:I} (q:Port G (.inl i)) : varAt G q.val.1=i := by
  obtain ⟨⟨w,b⟩,h⟩:=q
  cases b with
  | false => exact Sum.inl.inj h
  | true => exact Sum.noConfusion h

theorem satisfies (z:I→Bool) (x:Wire G→Bool) :
    (∀v,condition G z v (fun q=>x q.val.1)) ↔ x=canonical G z ∧ G.pos z := by
  constructor
  · intro h
    have can : x=canonical G z := by
      funext w
      have pin := h (Sum.inr (Sum.inl (varAt G w)))
      have copy := h (Sum.inl (varAt G w)) (⟨(w,false),rfl⟩:Port G (.inl (varAt G w)))
      exact copy.trans pin
    refine ⟨can,(actual G z).mp (fun e he=>?_)⟩
    subst x
    exact h (Sum.inr (Sum.inr ⟨e,he⟩))
  · rintro ⟨rfl,pos⟩ (i|i|e)
    · intro q; exact congrArg z (variable_owner G q)
    · rfl
    · exact (actual G z).mpr pos e.val e.property

theorem factors {R:Type} [CommRing R] (ψ:R→+*ZMod 2) (z:I→Bool) (x:Wire G→Bool) :
    ψ (∏v,table G R z v (fun q=>x q.val.1))≠0 ↔ x=canonical G z ∧ G.pos z := by
  rw [←satisfies G z x]
  simp [table,map_prod,Finset.prod_ne_zero_iff,apply_ite]

theorem pins_private {R:Type} [Zero R] [One R] (z z':I→Bool) (i:I) (agree:∀j,j≠i→z j=z' j)
    (v:Site G) (other:v≠Sum.inr (Sum.inl i)) : table G R z v=table G R z' v := by
  rcases v with v|v|e
  · rfl
  · have ne:v≠i := by simpa using other
    funext x; by_cases h:x (unitCopy G v)=z' v <;> simp [table,condition,agree v ne,h]
  · rfl

theorem wire_number : Fintype.card (Wire G)=Fintype.card I+2*(graphEdges G).card := by
  simp [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

theorem site_number : Fintype.card (Site G)=2*Fintype.card I+(graphEdges G).card := by
  simp [Fintype.card_sum]; omega

end Paper7.NormalBarrier.PinnedHost

#print axioms Paper7.NormalBarrier.PinnedHost.factors
#print axioms Paper7.NormalBarrier.PinnedHost.pins_private
