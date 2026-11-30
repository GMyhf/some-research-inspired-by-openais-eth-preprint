import Paper7.CircuitBlocksBoundaryDegree

namespace Paper7.CircuitBlocks.Boundary.Chain
set_option maxHeartbeats 800000
open scoped BigOperators
open NativeNetwork
variable {S B R : Type} [Fintype S] [Fintype B] [CommRing R] (C : Chain S B)
attribute [local instance] Classical.propDecidable

def Table:= (b:B)→(C.incidence b→Bool)→R
def leaf (p : C.Pin):C.ports (.inr p):=⟨(.inl p,true),rfl⟩

noncomputable def tables (f : C.Table (R:=R)):(v:C.Vertex)→(C.ports v→Bool)→R
  | .inl b,x=>f b (fun q=>x (C.blockPort b q))
  | .inr p,x=>if ∀u,x u=x (C.leaf p) then 1 else 0

noncomputable def network (f : C.Table (R:=R)):Net R:=SourceHost.subdivide C.endpoint (C.tables f)

def read (b : B) (y : C.Wire→Bool) (p : C.incidence b):Bool:=y (.inl p.val)

theorem row_product (f : C.Table (R:=R)) (y : C.Wire→Bool):
    (∏v:C.Vertex,C.tables f v (fun e=>y e.val.1))=(if C.Stable y then ∏b,f b (C.read b y) else 0):=by
  classical
  rw [Fintype.prod_sum_type]
  change (∏b,f b (C.read b y))*(∏p:C.Pin,if ∀u:C.ports (.inr p),y u.val.1=y (.inl p) then (1:R) else 0)=_
  by_cases yes:C.Stable y
  · rw [if_pos yes]
    have on_: (∏p:C.Pin,if ∀u:C.ports (.inr p),y u.val.1=y (.inl p) then (1:R) else 0)=1:=by
      apply Finset.prod_eq_one;intro p _;apply if_pos;intro u;exact yes p u.val u.property
    rw [on_,mul_one]
  · rw [if_neg yes];unfold Stable at yes;push_neg at yes
    obtain ⟨p,u,h,bad⟩:=yes
    have no_ : ¬∀z:C.ports (.inr p),y z.val.1=y (.inl p):=fun all_=>bad (all_ ⟨u,h⟩)
    have zero_:(∏q:C.Pin,if ∀u:C.ports (.inr q),y u.val.1=y (.inl q) then (1:R) else 0)=0:=by
      apply Finset.prod_eq_zero (Finset.mem_univ p);exact if_neg no_
    rw [zero_,mul_zero]

theorem contraction (f : C.Table (R:=R)):
    NativeNetwork.contraction (C.network f)=∑a:S→Bool,∏b,f b (fun q=>a q.val.1):=by
  classical
  rw [network,SourceHost.subdivision,SourceHost.original]
  let term:=fun y:C.Wire→Bool=>if C.Stable y then ∏b,f b (C.read b y) else 0
  trans ∑y,term y
  · apply Finset.sum_congr
    · exact congrArg (@Finset.univ (C.Wire→Bool)) (Subsingleton.elim _ _)
    · intro y _;exact C.row_product f y
  rw [←Fintype.sum_subtype_add_sum_subtype (C.Stable) term]
  have excluded:(∑y:{u:C.Wire→Bool // ¬C.Stable u},term y.val)=0:=Finset.sum_eq_zero (fun y _=>if_neg y.property)
  rw [excluded,add_zero,←Equiv.sum_comp C.consistent (fun a=>∏b,f b (fun q=>a q.val.1))]
  apply Finset.sum_congr rfl;intro y _
  change (if C.Stable y.val then ∏b,f b (C.read b y.val) else 0)=∏b,f b _
  rw [if_pos y.property]
  apply Finset.prod_congr rfl;intro b _
  apply congrArg (f b);funext q
  exact congrFun ((C.stable y.val).mp y.property) (.inl q.val)

end Paper7.CircuitBlocks.Boundary.Chain
#print axioms Paper7.CircuitBlocks.Boundary.Chain.contraction

