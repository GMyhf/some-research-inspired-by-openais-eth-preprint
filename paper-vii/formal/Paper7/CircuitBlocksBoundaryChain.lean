import Paper7.AlgebraSubdivision
import Paper7.CircuitBlocksIncident

namespace Paper7.CircuitBlocks.Boundary

structure Chain (S B : Type) where
  extra : S→ℕ
  block : ((s : S)×Fin (extra s+1))→B

namespace Chain
variable {S B : Type} (C : Chain S B)

abbrev Pin:= (s : S)×Fin (C.extra s+1)
abbrev Link:= (s : S)×Fin (C.extra s)
abbrev Wire:=C.Pin⊕C.Link
abbrev Vertex:=B⊕C.Pin

def older (u : C.Link):C.Pin:=⟨u.1,u.2.castSucc⟩
def newer (u : C.Link):C.Pin:=⟨u.1,u.2.succ⟩
def endpoint : C.Wire×Bool→C.Vertex
  | (.inl p,false)=>.inl (C.block p)
  | (.inl p,true)=>.inr p
  | (.inr e,false)=>.inr (C.older e)
  | (.inr e,true)=>.inr (C.newer e)
def name : C.Wire→S:=Sum.elim Sigma.fst Sigma.fst
def copy (x : S→Bool) (u : C.Wire):=x (C.name u)
def root (y : C.Wire→Bool) (s : S):=y (.inl ⟨s,0⟩)
def Stable (y : C.Wire→Bool):Prop:=
  ∀p : C.Pin,∀u : C.Wire×Bool,C.endpoint u=.inr p→y u.1=y (.inl p)

theorem index_of_endpoint (p : C.Pin) (u : C.Wire×Bool) (h:C.endpoint u=.inr p):C.name u.1=p.1:=by
  rcases u with ⟨a|e,b⟩ <;>cases b
  · exact (Sum.inl_ne_inr h).elim
  · exact congrArg Sigma.fst (Sum.inr.inj h)
  · exact congrArg Sigma.fst (Sum.inr.inj h)
  · exact congrArg Sigma.fst (Sum.inr.inj h)

theorem propagate (y : C.Wire→Bool) (h:C.Stable y) (s : S) (i : Fin (C.extra s+1)):
    y (.inl ⟨s,i⟩)=C.root y s:=by
  obtain ⟨j,hj⟩:=i
  induction j with
  | zero=>rfl
  | succ j ih=>
    let e:C.Link:=⟨s,⟨j,by omega⟩⟩
    have a:=h (C.older e) (.inr e,false) rfl
    have b:=h (C.newer e) (.inr e,true) rfl
    exact b.symm.trans (a.trans (ih (by omega)))

theorem stable (y : C.Wire→Bool):C.Stable y↔y=C.copy (C.root y):=by
  constructor
  · intro h;funext u;cases u with
    | inl p=>exact C.propagate y h p.1 p.2
    | inr e=>exact (h (C.older e) (.inr e,false) rfl).trans (C.propagate y h e.1 e.2.castSucc)
  · intro eq p u hit;rw [congrFun eq u.1,congrFun eq (.inl p)];exact congrArg (C.root y) (C.index_of_endpoint p u hit)

def consistent : {y : C.Wire→Bool // C.Stable y} ≃ (S→Bool) where
  toFun y:=C.root y.val
  invFun x:=⟨C.copy x,fun p u h=>congrArg x (C.index_of_endpoint p u h)⟩
  left_inv y:=Subtype.ext ((C.stable y.val).mp y.property).symm
  right_inv _:=rfl

def incidence (b : B):={p : C.Pin // C.block p=b}
def ports (v : C.Vertex):={u : C.Wire×Bool // C.endpoint u=v}
def blockPort (b : B) (p : C.incidence b):C.ports (.inl b):=⟨(.inl p.val,false),congrArg Sum.inl p.property⟩
theorem block_bijective (b : B):Function.Bijective (C.blockPort b):=by
  constructor
  · intro p q h;exact Subtype.ext (Sum.inl.inj (congrArg (fun z=>(z : C.ports (.inl b)).val.1) h))
  · rintro ⟨⟨p|e,z⟩,h⟩ <;>cases z
    · exact ⟨⟨p,Sum.inl.inj h⟩,rfl⟩
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim

variable [Fintype S]
theorem edge_bound: Fintype.card (C.Wire×Bool)≤4*Fintype.card C.Pin:=by
  have inj:Function.Injective C.older:=by
    rintro ⟨s,i⟩ ⟨t,j⟩ eq;have same:s=t:=congrArg Sigma.fst eq;subst t
    have vals:i.val=j.val:=congrArg (fun z:C.Pin=>z.2.val) eq
    exact congrArg (fun u : Fin (C.extra s)=>(⟨s,u⟩:C.Link)) (Fin.ext vals)
  have le:=Fintype.card_le_of_injective C.older inj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum];omega

end Chain
end Paper7.CircuitBlocks.Boundary
#print axioms Paper7.CircuitBlocks.Boundary.Chain.consistent
#print axioms Paper7.CircuitBlocks.Boundary.Chain.edge_bound

