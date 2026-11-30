import Paper7.CircuitBlocksBoundaryLinkIndex
import Paper7.CircuitBlocksBoundaryNextPin
import Paper7.NativeGraphOriginalSource

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitLanguages.Relativized

def wires (O : Owners w g b) (p : Program (Gate (Fin w)) g):=total O p+linkCount O p
def vertices (O : Owners w g b) (p : Program (Gate (Fin w)) g):=b+total O p
def sides:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=decide (i.val=1)
  left_inv b:=by cases b <;>rfl
  right_inv i:=by fin_cases i <;>rfl
noncomputable def vertexId (O : Owners w g b) (p : Program (Gate (Fin w)) g):(chain O p).Vertex≃Fin (vertices O p):=
  (Equiv.sumCongr (.refl _) (pinOrder O p)).trans finSumFinEquiv
noncomputable def wireId (O : Owners w g b) (p : Program (Gate (Fin w)) g):(chain O p).Wire≃Fin (wires O p):=
  (Equiv.sumCongr (pinOrder O p) (linksOrder O p)).trans finSumFinEquiv
noncomputable def edgeId (O : Owners w g b) (p : Program (Gate (Fin w)) g):(chain O p).Wire×Bool≃Fin (wires O p*2):=
  (Equiv.prodCongr (wireId O p) sides).trans finProdFinEquiv

noncomputable def leftId (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : Fin (wires O p*2)):Fin (vertices O p):=
  vertexId O p ((chain O p).endpoint ((edgeId O p).symm e))
noncomputable def rightId (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : Fin (wires O p*2)):Fin (wires O p):=
  wireId O p ((edgeId O p).symm e).1
noncomputable def file (O : Owners w g b) (p : Program (Gate (Fin w)) g) (Y X : Fin (wires O p*2)→Bool):List Bool:=
  NativeGraphTrial.rawEdges (leftId O p) (rightId O p) Y X

theorem id_at (O : Owners w g b) (p : Program (Gate (Fin w)) g) (wire : (chain O p).Wire) (z : Bool):
    (edgeId O p (wire,z)).val=(wireId O p wire).val*2+z.toNat:=by
  change (Ordinal.linear (wireId O p wire) (sides z)).val=_
  rw [Ordinal.linear_value];cases z <;>rfl

theorem bare_ends (O : Owners w g b) (p : Program (Gate (Fin w)) g) (wire : (chain O p).Wire) (side : Bool):
    leftId O p (edgeId O p (wire,side))=vertexId O p ((chain O p).endpoint (wire,side)) ∧
      rightId O p (edgeId O p (wire,side))=wireId O p wire:=by simp [leftId,rightId]

theorem spoke_ends (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin) (t : Bool):
    let key:=addr (signal O p q.1)*b+((chain O p).block q).val;let k:=CompactRank.count (flag O p) key
    let e:=edgeId O p (.inl q,t)
    e.val=k*2+t.toNat ∧ (rightId O p e).val=k ∧ (leftId O p e).val=(if t then b+k else ((chain O p).block q).val):=by
  have E:=bare_ends O p (.inl q) t;have P:=pin_number O p q;dsimp only;rw [id_at,E.1,E.2]
  change _*2+_= _ ∧ _=_ ∧ _=_
  have z:(wireId O p (.inl q)).val=(pinOrder O p q).val:=rfl
  rw [z,P];refine ⟨rfl,rfl,?_⟩
  cases t with | false=>rfl | true=>change b+(pinOrder O p q).val=b+_;rw [P]

theorem link_ends (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : (chain O p).Link) (t : Bool):
    let key:=addr (signal O p e.1)*b+((chain O p).block ((chain O p).older e)).val
    let k:=CompactRank.count (flag O p) key;let l:=total O p+CompactRank.count (linkFlag O p) key
    let j:=edgeId O p (.inr e,t)
    j.val=l*2+t.toNat ∧ (rightId O p j).val=l ∧ (leftId O p j).val=b+k+t.toNat:=by
  have E:=bare_ends O p (.inr e) t;have P:=pin_number O p ((chain O p).older e);dsimp only;rw [id_at,E.1,E.2]
  have z:(wireId O p (.inr e)).val=total O p+(linksOrder O p e).val:=rfl
  rw [z,link_number];refine ⟨rfl,rfl,?_⟩
  cases t with
  | false=>change b+(pinOrder O p ((chain O p).older e)).val=b+_+0;rw [P,Nat.add_zero];rfl
  | true=>change b+(pinOrder O p ((chain O p).newer e)).val=b+_+1;rw [following_number,P,Nat.add_assoc];rfl

theorem edge_count (O : Owners w g b) (p : Program (Gate (Fin w)) g):wires O p*2≤4*interfaces O p:=by
  have eq:=Fintype.card_congr (edgeId O p);rw [Fintype.card_fin] at eq
  exact eq.symm.le.trans (physical_geometry O p).1

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.spoke_ends
#print axioms Paper7.CircuitBlocks.Boundary.Source.link_ends

