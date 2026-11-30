import Paper7.AlgebraPermissionCoreSegment

/-! A proper inserted path occupies precisely the initial interval of
the global orbit clock rooted at its entry. -/
namespace Paper7.PermissionBridgeCoreClock
open Finset CycleCompletion PermissionCoreSegment HamiltonianClock

variable {V:Type} [Fintype V] [DecidableEq V] {s:Spanning V} {R:Finset V} {a d:R}
  (base:Segment s R a d)

include base in
omit [DecidableEq V] in
theorem inside (i:R):position s.val a.val s.property i.val=position base.order.val a base.order.property i:=by
  let tm:=position s.val a.val s.property
  have law:Legal base.order.val a (fun x:R=>tm x.val):=by
    refine ⟨(position_legal s.val a.val s.property).1,?_⟩
    intro x ne
    have xd:x≠d:=fun eq=>ne (eq ▸ base.close)
    have en:=base.inside x xd
    have avoids:s.val x.val≠a.val:=fun eq=>ne (Subtype.ext (en.symm.trans eq))
    exact (congrArg tm en.symm).trans ((position_legal s.val a.val s.property).2 x.val avoids)
  exact congrFun (clock_unique base.order.val a base.order.property _ law) i

include base in
omit [DecidableEq V] in
theorem member (x:V):x∈R ↔ position s.val a.val s.property x<R.card:=by
  constructor
  · intro hx
    rw [inside base (⟨x,hx⟩:R)]
    simpa only [Fintype.card_coe] using position_lt base.order.val a base.order.property ⟨x,hx⟩
  · intro hx
    let j:Fin (Fintype.card R):=⟨position s.val a.val s.property x,by simpa only [Fintype.card_coe] using hx⟩
    let i: R:=orbit base.order.val a base.order.property j
    have loc:position s.val a.val s.property i.val=position s.val a.val s.property x:=
      (inside base i).trans (congrArg Fin.val ((orbit base.order.val a base.order.property).symm_apply_apply j))
    exact (show i.val=x from (orbit s.val a.val s.property).symm.injective (Fin.ext loc)) ▸ i.property

#print axioms inside
#print axioms member
end Paper7.PermissionBridgeCoreClock
