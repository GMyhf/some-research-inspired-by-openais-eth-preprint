import Paper7.WilliamsIKWBoard
import Paper7.WilliamsIKWDesign
import Paper7.WilliamsIKWSlice

/-! One old round, after fixing coordinates outside the target graph, can
be re-expressed by an ordinary, explicitly bounded C1 over the target
coordinate bits. Only a bounded number of field symbols are looked up. -/
noncomputable section
namespace Paper7.WilliamsIKW.Fiber
open Finset FiniteThreshold CircuitEncoding Boards WilliamsCertificate
abbrev Width (m Q:ℕ):=(m+1)*bits Q
def fin {Q:ℕ} [NeZero Q] (z:ZMod Q):Fin Q:=⟨z.val,ZMod.val_lt z⟩
def payload {Q m:ℕ} [NeZero Q] (u:Fin m→ZMod Q) (z:ZMod Q) (i:Fin (Width m Q)):Bool:=
  let j:Fin (m+1)×Fin (bits Q):=finProdFinEquiv.symm i
  digits (bits Q) ((Fin.cons (α:=fun _:Fin (m+1)=>ZMod Q) z u) j.1).val j.2
def coordinate (j:Fin m) (b:Fin (bits Q)):Fin (Width m Q):=finProdFinEquiv (j.succ,b)
def proposed (m:ℕ) (b:Fin (bits Q)):Fin (Width m Q):=finProdFinEquiv (0,b)
theorem payload_cell {Q:ℕ} [NeZero Q] (u:Fin m→ZMod Q) (z:ZMod Q) (j b):
    payload u z (coordinate j b)=digits (bits Q) (u j).val b:=by simp [payload,coordinate]
theorem payload_last {Q:ℕ} [NeZero Q] (u:Fin m→ZMod Q) (z:ZMod Q) (b):
    payload u z (proposed m b)=digits (bits Q) z.val b:=by simp [payload,proposed]
theorem spells {Q:ℕ} [NeZero Q] {u v:ZMod Q}
    (same:digits (bits Q) u.val=digits (bits Q) v.val):u=v:=by
  have room:Q≤2^(bits Q):=by
    exact (Nat.lt_log2_self (n:=Q)).le
  have hu:=number_digits (bits Q) u.val ((ZMod.val_lt u).trans_le room)
  have hv:=number_digits (bits Q) v.val ((ZMod.val_lt v).trans_le room)
  have num:u.val=v.val:=hu.symm.trans ((congrArg number same).trans hv)
  exact (ZMod.natCast_zmod_val u).symm.trans ((congrArg (fun a:ℕ=>(a:ZMod Q)) num).trans (ZMod.natCast_zmod_val v))
theorem depends {X Y:Type} (g:X→Y) (f:X→Bool) (consistent:∀u v,g u=g v→f u=f v):
    ∃c:Y→Bool,∀u,c (g u)=f u:=by
  classical
  let c:=fun y=>if h:∃u,g u=y then f (Classical.choose h) else false
  refine ⟨c,?_⟩;intro u;have hit:∃v,g v=g u:=⟨u,rfl⟩
  rw [show c (g u)=f (Classical.choose hit) by simp only [c,dif_pos hit]]
  exact consistent _ _ (Classical.choose_spec hit)
theorem sparse {m Q:ℕ} [NeZero Q] (S:Finset (Fin m)) (f:(Fin m→ZMod Q)→Bool)
    (uses:∀u v,(∀j∈S,u j=v j)→f u=f v):
    ∃C:Circuit (Fin (Width m Q)),C.gates≤11*2^(S.card*bits Q) ∧
      ∀u y,C.eval (payload u y)=f u:=by
  classical
  let name:S≃Fin S.card:=(S.orderIsoOfFin rfl).symm.toEquiv
  let wire:=fun i:Fin (S.card*bits Q)=>
    let p:Fin S.card×Fin (bits Q):=finProdFinEquiv.symm i
    coordinate (name.symm p.1).val p.2
  let project:=fun u:Fin m→ZMod Q=>fun i=>payload u 0 (wire i)
  have determined:∀u v,project u=project v→f u=f v:=by
    intro u v equal;apply uses;intro j hj;apply spells;funext b
    let a:S:=⟨j,hj⟩
    have at_:=congrFun equal (finProdFinEquiv (name a,b))
    have atwire (p:Fin S.card×Fin (bits Q)):wire (finProdFinEquiv p)=coordinate (name.symm p.1).val p.2:=
      congrArg (fun h:Fin S.card×Fin (bits Q)=>coordinate (name.symm h.1).val h.2) (finProdFinEquiv.symm_apply_apply p)
    change payload u 0 (wire (finProdFinEquiv (name a,b)))=payload v 0 (wire (finProdFinEquiv (name a,b))) at at_
    rw [atwire,Equiv.symm_apply_apply,payload_cell,payload_cell] at at_
    exact at_
  obtain ⟨g,read⟩:=depends project f determined
  let T:=tableCircuit _ g;let C:=rewire wire T
  have eq_ (u:Fin m→ZMod Q) (y:ZMod Q):payload u y∘wire=project u:=by
    funext i;simp [Function.comp_apply,project,wire,payload_cell]
  refine ⟨C,(rewired wire T).1.le.trans (table_fee ..),?_⟩;intro u y
  rw [(rewired wire T).2,eq_,show T.eval=g from table_correct ..,read]
end Paper7.WilliamsIKW.Fiber
#print axioms Paper7.WilliamsIKW.Fiber.sparse
