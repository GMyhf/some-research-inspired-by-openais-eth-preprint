import Paper7.CircuitBlocksOriginalOwners
import Paper7.CircuitBlocksBoundaryDegree
import Mathlib.Data.List.NodupEquivFin

namespace Paper7.CircuitBlocks.Boundary
open SharedCircuit TruthCNF
open scoped BigOperators

def extra (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):=(roster O p q).length-1
theorem places (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):
    extra O p q+1=(roster O p q).length:=by
  have h:=List.length_pos_of_mem (owns O p q);unfold extra;omega

def order (O : Owners w g B) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port):
    Fin (extra O p q+1) ≃ {b // b∈roster O p q}:=
  (finCongr (places O p q)).trans (List.Nodup.getEquiv (roster O p q) (roster_exact O p q).1)

def chain (O : Owners w g B) (p : Program (Gate (Fin w)) g):Chain (placement O p).Port (Fin B):=
  ⟨extra O p,fun ⟨q,i⟩=>(order O p q i).val⟩

def position (O : Owners w g B) (p : Program (Gate (Fin w)) g) (b : Fin B)
    (q : {s : (placement O p).Port // (placement O p).Touches p b s}):(chain O p).incidence b:=
  let t:{k // k∈roster O p q.val}:=⟨b,((roster_exact O p q.val).2 b).mpr q.property⟩
  ⟨⟨q.val,(order O p q.val).symm t⟩,congrArg Subtype.val ((order O p q.val).apply_symm_apply t)⟩

def incident (O : Owners w g B) (p : Program (Gate (Fin w)) g) (b : Fin B):
    (chain O p).incidence b ≃ {s : (placement O p).Port // (placement O p).Touches p b s} where
  toFun q:=⟨q.val.1,((roster_exact O p q.val.1).2 b).mp (by have h: (order O p q.val.1 q.val.2).val=b:=q.property;exact (congrArg (fun b' : Fin B=>b'∈roster O p q.val.1) h).mp (order O p q.val.1 q.val.2).property)⟩
  invFun:=position O p b
  left_inv q:=by
    rcases q with ⟨⟨s,i⟩,h⟩;apply Subtype.ext
    apply congrArg (fun j : Fin (extra O p s+1)=>(⟨s,j⟩:(chain O p).Pin))
    apply (order O p s).injective
    change (order O p s) ((order O p s).symm _)=(order O p s) i
    rw [Equiv.apply_symm_apply];apply Subtype.ext;exact h.symm
  right_inv _:=rfl

def interfaces (O : Owners w g B) (p : Program (Gate (Fin w)) g):=∑q:(placement O p).Port,(roster O p q).length

theorem actual_pins (O : Owners w g B) (p : Program (Gate (Fin w)) g):
    Fintype.card (chain O p).Pin=interfaces O p:=by
  unfold Chain.Pin;rw [Fintype.card_sigma]
  change (∑q:(placement O p).Port,Fintype.card (Fin (extra O p q+1)))=_
  simp only [Fintype.card_fin,places];rfl

def maxPorts (O : Owners w g B) (p : Program (Gate (Fin w)) g):=Finset.univ.sup (fun b:Fin B=>Fintype.card ((chain O p).incidence b))
theorem physical_geometry (O : Owners w g B) (p : Program (Gate (Fin w)) g):
    let C:=chain O p
    Fintype.card (C.Wire×Bool)≤4*interfaces O p ∧ (∀v:C.Vertex,Fintype.card (C.ports v)≤max (maxPorts O p) 3) ∧
      ∀u:C.Wire,Fintype.card {e : C.Wire×Bool // e.1=u}≤max (maxPorts O p) 3:=by
  let C:=chain O p;have M:=C.edge_bound;rw [actual_pins] at M
  exact ⟨M,C.degree_bound (maxPorts O p) (fun b=>Finset.le_sup (f:=fun b=>Fintype.card (C.incidence b)) (Finset.mem_univ b))⟩

end Paper7.CircuitBlocks.Boundary
#print axioms Paper7.CircuitBlocks.Boundary.physical_geometry

