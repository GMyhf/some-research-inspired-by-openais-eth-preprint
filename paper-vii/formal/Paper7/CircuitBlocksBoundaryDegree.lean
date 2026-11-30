import Paper7.CircuitBlocksBoundaryChain

namespace Paper7.CircuitBlocks.Boundary.Chain
variable {S B : Type} (C : Chain S B)

def tag : C.Wire×Bool→Fin 3
  | (.inl _,_)=>0
  | (.inr _,false)=>1
  | (.inr _,true)=>2

def recover (p : C.Pin) (t : Fin 3):Option (C.Wire×Bool):=
  if t=0 then some (.inl p,true)
  else if t=1 then if h:p.2.val<C.extra p.1 then some (.inr ⟨p.1,⟨p.2.val,h⟩⟩,false) else none
  else if h:0<p.2.val then some (.inr ⟨p.1,⟨p.2.val-1,by have:=p.2.isLt;omega⟩⟩,true) else none

theorem recovered (p : C.Pin) (u : C.Wire×Bool) (at_ : C.endpoint u=.inr p):
    C.recover p (C.tag u)=some u:=by
  rcases u with ⟨q|e,b⟩ <;>cases b
  · exact (Sum.inl_ne_inr at_).elim
  · obtain rfl:=Sum.inr.inj at_;rfl
  · obtain rfl:=Sum.inr.inj at_;rcases e with ⟨s,i⟩
    change (if h:i.val<C.extra s then some (Sum.inr (⟨s,⟨i.val,h⟩⟩:C.Link),false) else none)=some ((Sum.inr (⟨s,i⟩:C.Link):C.Wire),false)
    rw [dif_pos i.isLt]
  · obtain rfl:=Sum.inr.inj at_;rcases e with ⟨s,i⟩
    simp only [newer,tag,recover,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,Fin.val_succ,Nat.zero_lt_succ,dif_pos,
      Nat.add_sub_cancel_right]

instance incidentFintype [Fintype S] [DecidableEq B] (b : B):Fintype (C.incidence b):=by
  unfold incidence;infer_instance
instance portFintype [Fintype S] [DecidableEq S] [DecidableEq B] (v : C.Vertex):Fintype (C.ports v):=by
  unfold ports;infer_instance

variable [Fintype S] [DecidableEq S] [DecidableEq B]
theorem copy_degree (p : C.Pin):Fintype.card (C.ports (.inr p))≤3:=by
  let f:=fun x:C.ports (.inr p)=>C.tag x.val
  have inj:Function.Injective f:=by
    intro x y eq;apply Subtype.ext;apply Option.some.inj
    exact (C.recovered p x.val x.property).symm.trans ((congrArg (C.recover p) eq).trans (C.recovered p y.val y.property))
  exact (Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_fin _)

theorem block_degree (b : B):Fintype.card (C.ports (.inl b))=Fintype.card (C.incidence b):=
  (Fintype.card_congr (Equiv.ofBijective (C.blockPort b) (C.block_bijective b))).symm

theorem degree_bound (d : ℕ) (maxPorts:∀b,Fintype.card (C.incidence b)≤d):
    (∀v:C.Vertex,Fintype.card (C.ports v)≤max d 3) ∧
    ∀u:C.Wire,Fintype.card {p : C.Wire×Bool // p.1=u}≤max d 3:=by
  constructor
  · intro v;cases v with
    | inl b=>rw [C.block_degree];exact (maxPorts b).trans (Nat.le_max_left ..)
    | inr p=>exact (C.copy_degree p).trans (Nat.le_max_right ..)
  · intro u;let f:=fun p:{e : C.Wire×Bool // e.1=u}=>p.val.2
    have inj:Function.Injective f:=by intro a b eq;exact Subtype.ext (Prod.ext (a.property.trans b.property.symm) eq)
    have bound:=Fintype.card_le_of_injective f inj
    rw [Fintype.card_bool] at bound;exact bound.trans ((by decide : 2≤3).trans (Nat.le_max_right ..))

end Paper7.CircuitBlocks.Boundary.Chain
#print axioms Paper7.CircuitBlocks.Boundary.Chain.degree_bound

