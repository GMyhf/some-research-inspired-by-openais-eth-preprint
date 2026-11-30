import Paper7.AlgebraBridgeOrdinaryChildren

/-! The actual printed children retain the original bridge product
law. The increasing compact numbering changes no paths or factors. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open PermissionBridgeReach PermissionBridgeSplit PermissionBridgeBrute

def Endpoint.count (p:Endpoint):ℕ:=(paths p.query.graph.edge p.query.first p.query.second).card

namespace Splitting
def leftEquiv (p:Splitting):p.left.selection.mask.members≃p.toFound.cut.S where
  toFun x:=⟨x.val,by rw [←p.left_members];exact x.property⟩
  invFun y:=⟨y.val,by change y.val∈p.leftSelection.mask.members;rw [p.left_members];exact y.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

def rightEquiv (p:Splitting):p.right.selection.mask.members≃{x:Fin p.endpoint.query.graph.n//x∉p.toFound.cut.S} where
  toFun x:=⟨x.val,by
    have h:x.val∈p.toFound.cut.Sᶜ:=by rw [←p.right_members];exact x.property
    exact Finset.mem_compl.mp h⟩
  invFun y:=⟨y.val,by
    change y.val∈p.rightSelection.mask.members
    rw [p.right_members]
    exact Finset.mem_compl.mpr y.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem left_value (p:Splitting):p.left.child.count=
    Nat.card (Paths (restricted p.endpoint.query.graph.edge)
      (⟨p.endpoint.query.first,p.toFound.cut.start⟩:p.toFound.cut.S) p.toFound.cut.u):=by
  let X:=fun x y:p.left.selection.mask.members=>p.endpoint.query.graph.edge x.val y.val
  let Y:=fun x y:p.toFound.cut.S=>p.endpoint.query.graph.edge x.val y.val
  have same (x y:p.left.selection.mask.members):Y (p.leftEquiv x) (p.leftEquiv y)=X x y:=rfl
  have change_:=(PermissionBridgeReindex.counts p.leftEquiv X Y same
    ⟨p.left.first,p.left.first_in⟩ ⟨p.left.second,p.left.second_in⟩).symm
  exact (p.left.actual_count.trans change_).trans (path_count Y ⟨p.endpoint.query.first,p.toFound.cut.start⟩ p.toFound.cut.u)

theorem right_value (p:Splitting):p.right.child.count=
    Nat.card (Paths (restricted p.endpoint.query.graph.edge) p.toFound.cut.v
      (⟨p.endpoint.query.second,p.outside⟩:{x:Fin p.endpoint.query.graph.n//x∉p.toFound.cut.S})):=by
  let X:=fun x y:p.right.selection.mask.members=>p.endpoint.query.graph.edge x.val y.val
  let Y:=fun x y:{x:Fin p.endpoint.query.graph.n//x∉p.toFound.cut.S}=>p.endpoint.query.graph.edge x.val y.val
  have same (x y:p.right.selection.mask.members):Y (p.rightEquiv x) (p.rightEquiv y)=X x y:=rfl
  have change_:=(PermissionBridgeReindex.counts p.rightEquiv X Y same
    ⟨p.right.first,p.right.first_in⟩ ⟨p.right.second,p.right.second_in⟩).symm
  exact (p.right.actual_count.trans change_).trans (path_count Y p.toFound.cut.v ⟨p.endpoint.query.second,p.outside⟩)

theorem product (p:Splitting) (large:3≤p.endpoint.query.graph.n)
    (arc:p.endpoint.query.graph.edge p.toFound.cut.u.val p.toFound.cut.v.val=true):
    p.endpoint.count=p.left.child.count*p.right.child.count:=by
  rw [left_value,right_value]
  change (paths p.endpoint.query.graph.edge p.endpoint.query.first p.endpoint.query.second).card=_
  rw [path_count]
  exact PermissionBridgeSplit.product p.endpoint.query.graph.edge p.toFound.cut.S p.toFound.cut.u p.toFound.cut.v
    p.toFound.cut.crossing p.endpoint.query.first p.endpoint.query.second p.toFound.cut.start p.outside
    (by simpa only [Fintype.card_fin] using large) arc

end Splitting
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Splitting.product
