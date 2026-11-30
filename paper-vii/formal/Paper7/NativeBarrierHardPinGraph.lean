import Paper7.NativeBarrierHardPinComb
import Paper7.CNFPortNetwork

/-! Source occurrence edges and interior tree edges are separate objects.
There are two real ends for each unsubdivided edge. Clause signs are read
from the original row and each copy tensor reads its own incident ends. -/
namespace Paper7.NativeHardPins.Sparse
open DefinitionalCNF
open scoped BigOperators

structure Ports {V:Type} (F:CNF V) where
  degree:V→ℕ
  number:(p:CNFCloning.Position F)→Fin (degree (CNFCloning.owner F p))
  identify:(v:V)→Fin (degree v)→CNFCloning.Fiber F v
  inverse:(p:CNFCloning.Position F)→(identify _ (number p)).val=p

noncomputable def canonical (F:CNF V):Ports F where
  degree:=CNFCloning.count F
  number p:=Fintype.equivFin _ ⟨p,rfl⟩
  identify v:=(Fintype.equivFin (CNFCloning.Fiber F v)).symm
  inverse p:=congrArg Subtype.val ((Fintype.equivFin (CNFCloning.Fiber F _)).symm_apply_apply ⟨p,rfl⟩)

variable {V:Type} {F:CNF V}
abbrev Edge (P:Ports F):=Σv,Comb.Edge (P.degree v)
abbrev Copies (P:Ports F):=Σv,Fin (Comb.nodes (P.degree v))
abbrev Vertex (P:Ports F):=Copies P ⊕ Fin F.length

def endpoint (P:Ports F) : Edge P×Bool→Vertex P
  | (⟨v,.inl i⟩,false)=>.inl ⟨v,Comb.external _ i⟩
  | (⟨v,.inl i⟩,true)=>.inr (P.identify v i).val.1
  | (⟨v,.inr i⟩,false)=>.inl ⟨v,Comb.parent _ i⟩
  | (⟨v,.inr i⟩,true)=>.inl ⟨v,Comb.child _ i⟩
abbrev Port (P:Ports F) (v:Vertex P):={e:Edge P×Bool // endpoint P e=v}

def localPort (P:Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))) :
    (e:Comb.Edge (P.degree v))→Comb.attached _ q e→Port P (.inl ⟨v,q⟩)
  | .inl i,h=>⟨(⟨v,.inl i⟩,false),by change Sum.inl (⟨v,Comb.external _ i⟩:Copies P)=(Sum.inl ⟨v,q⟩:Vertex P);rw [show Comb.external _ i=q from h]⟩
  | .inr j,h=>if eq:Comb.parent _ j=q then
      ⟨(⟨v,.inr j⟩,false),by change Sum.inl (⟨v,Comb.parent _ j⟩:Copies P)=(Sum.inl ⟨v,q⟩:Vertex P);rw [eq]⟩
    else ⟨(⟨v,.inr j⟩,true),by change Sum.inl (⟨v,Comb.child _ j⟩:Copies P)=(Sum.inl ⟨v,q⟩:Vertex P);rw [h.resolve_left eq]⟩

theorem local_edge (P:Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v)))
    (i:Comb.Edge (P.degree v)) (h:Comb.attached _ q i):(localPort P v q i h).val.1=⟨v,i⟩:=by
  cases i with|inl i=>rfl|inr j=>simp only [localPort];split <;>rfl

def clausePort (P:Ports F) (c:Fin F.length) (i:PortPolynomial.Port (CNFPortNetwork.clauseEnd F) c):Port P (.inr c):=
  ⟨(⟨CNFCloning.owner F i.val,.inl (P.number i.val)⟩,true),by change Sum.inr (P.identify _ (P.number i.val)).val.1=Sum.inr c;rw [P.inverse];exact congrArg Sum.inr i.property⟩

def equal (P:Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))) (spin:Port P (.inl ⟨v,q⟩)→Bool):Prop:=
  ∀a,(ha:Comb.attached _ q a)→∀b,(hb:Comb.attached _ q b)→spin (localPort P v q a ha)=spin (localPort P v q b hb)

noncomputable def tensor {R:Type} [CommRing R] (P:Ports F):(u:Vertex P)→(Port P u→Bool)→R
  | .inl ⟨v,q⟩,s=>by classical exact if equal P v q s then 1 else 0
  | .inr c,s=>CNFPortNetwork.clauseTable F c (s∘clausePort P c)

theorem variable_value (P:Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))) (x:Edge P→Bool):
    equal P v q (fun e=>x e.val.1) ↔ Comb.EqualAt (P.degree v) q (fun e=>x ⟨v,e⟩):=by
  unfold equal Comb.EqualAt; simp only [local_edge]

theorem clause_edge (P:Ports F) (c:Fin F.length) (i:PortPolynomial.Port (CNFPortNetwork.clauseEnd F) c):
    (clausePort P c i).val.1=⟨CNFCloning.owner F i.val,.inl (P.number i.val)⟩:=rfl

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.variable_value

