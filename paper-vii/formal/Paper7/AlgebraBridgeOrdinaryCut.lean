import Paper7.AlgebraBridgeOrdinaryFind
import Paper7.AlgebraBridgeOrdinaryInduce
import Paper7.AlgebraBridgeOrdinaryLeaf

/-! Decode the actual first bridge and orient its two real component
bitmaps using the supplied endpoint. The bridge witness below is an
indexing proof of the original finder, not additional source data. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

theorem flipped_table {α:Type} (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool):
    Prints (fun x=>table (f x)) (fun x=>table (fun i=>!(f x i))):=by
  have map_ (xs:Word):xs.flatMap (fun b=>[!b])=xs.map Bool.not:=by
    induction xs with
    | nil=>rfl
    | cons b xs ih=>simp only [List.flatMap_cons,List.map_cons,ih];rfl
  apply (substitute (fun x=>table (f x)) (fun b=>[!b])).congr
  intro x
  rw [map_,table_ofFn,table_ofFn,List.map_ofFn]
  rfl

structure Found where
  endpoint:Endpoint
  edge:{e:Fin endpoint.query.graph.n×Fin endpoint.query.graph.n //
    PermissionBridgeCycles.isBridge endpoint.query.graph.edge e.1 e.2=true}
  selected:PermissionBridgeFind.find endpoint.query.graph.edge=some edge

namespace Found
def raw (p:Found):Word:=p.endpoint.raw
def rootQuery (p:Found):ReachQuery:=⟨p.endpoint.query.graph,p.endpoint.query.first⟩
def edgeQuery (p:Found):ArcQuery:=⟨p.endpoint.query.graph,p.edge.val.1,p.edge.val.2⟩
def side (p:Found):Finset (Fin p.endpoint.query.graph.n):=
  PermissionBridgeCycles.side p.endpoint.query.graph.edge p.edge.val.1 p.edge.val.2
def cut (p:Found):PermissionBridgeFind.Cut p.endpoint.query.graph.edge p.endpoint.query.first:=
  PermissionBridgeFind.orient p.endpoint.query.graph.edge p.endpoint.query.first p.edge.val.1 p.edge.val.2 p.edge.property

theorem code:N raw (fun p=>(finProdFinEquiv p.edge.val).val+1):=by
  have src:Computes raw raw:=(copy raw).computes
  have value: N raw (fun p=>(p.rootQuery).bridgeCode):=
    (src.second.first.both src.second.second.first).then_ (ReachQuery.original_find.reindex rootQuery)
  apply value.congr
  intro p
  change tally ((PermissionBridgeFind.find p.endpoint.query.graph.edge).elim 0
    (fun e=>(finProdFinEquiv e.val).val+1))=_
  rw [p.selected];rfl

theorem index:N raw (fun p=>(finProdFinEquiv p.edge.val).val):=
  (minus code (const raw 1)).congr (fun p=>by dsimp only;rw [Nat.add_sub_cancel])

theorem dimension:N raw (fun p=>p.endpoint.query.graph.n):=(copy raw).computes.second.first.first
theorem positive (p:Found):0<p.endpoint.query.graph.n:=Nat.zero_lt_of_lt p.endpoint.query.first.isLt

theorem row:N raw (fun p=>p.edge.val.1.val):=by
  apply (quot index dimension positive).congr
  intro p
  exact congrArg (fun q:Fin p.endpoint.query.graph.n×Fin p.endpoint.query.graph.n=>tally q.1.val)
    (finProdFinEquiv.symm_apply_apply p.edge.val)

theorem col:N raw (fun p=>p.edge.val.2.val):=by
  apply (rem_ index dimension positive).congr
  intro p
  exact congrArg (fun q:Fin p.endpoint.query.graph.n×Fin p.endpoint.query.graph.n=>tally q.2.val)
    (finProdFinEquiv.symm_apply_apply p.edge.val)

theorem side_file:Computes raw (fun p=>table (fun x=>decide (x∈p.side))):=
  ((copy raw).computes.second.first.both (row.both col)).then_ (ArcQuery.side_file.reindex edgeQuery)

theorem start_inside:Computes raw (fun p=>[decide (p.endpoint.query.first∈p.side)]):=
  table_read (fun p:Found=>p.endpoint.query.graph.n) (fun p x=>decide (x∈p.side))
    (fun p=>p.endpoint.query.first) (copy raw).computes.second.second.first side_file

theorem cut_set (p:Found):p.cut.S=if p.endpoint.query.first∈p.side then p.side else p.sideᶜ:=by
  by_cases h:p.endpoint.query.first∈p.side
  all_goals
    unfold side at h
    simp [cut,PermissionBridgeFind.orient,side,h]

private def leftIndex {n:ℕ} {G:Fin n→Fin n→Bool} {a:Fin n}
    (C:PermissionBridgeFind.Cut G a):ℕ:=C.u.val.val
private def rightIndex {n:ℕ} {G:Fin n→Fin n→Bool} {a:Fin n}
    (C:PermissionBridgeFind.Cut G a):ℕ:=C.v.val.val

theorem cut_left (p:Found):p.cut.u.val.val=
    if p.endpoint.query.first∈p.side then p.edge.val.1.val else p.edge.val.2.val:=by
  change leftIndex p.cut=_
  unfold cut PermissionBridgeFind.orient side
  dsimp only
  split_ifs <;>rfl

theorem cut_right (p:Found):p.cut.v.val.val=
    if p.endpoint.query.first∈p.side then p.edge.val.2.val else p.edge.val.1.val:=by
  change rightIndex p.cut=_
  unfold cut PermissionBridgeFind.orient side
  dsimp only
  split_ifs <;>rfl

theorem mask_file:Computes raw (fun p=>table (fun x=>decide (x∈p.cut.S))):=by
  have flip:=side_file.then_ (flipped_table (fun p:Found=>p.endpoint.query.graph.n) (fun p x=>decide (x∈p.side))).computes
  apply (Loops.choose start_inside side_file flip).congr
  intro p
  by_cases h:p.endpoint.query.first∈p.side
  · simp only [decide_eq_true h,if_true,cut_set,if_pos h]
  · simp only [decide_eq_false h,cut_set,if_neg h]
    apply congrArg table
    funext x
    simp

theorem left_file:N raw (fun p=>p.cut.u.val.val):=
  (chooseN start_inside row col).congr (fun p=>by dsimp only;rw [cut_left];simp only [decide_eq_true_eq])

theorem right_file:N raw (fun p=>p.cut.v.val.val):=
  (chooseN start_inside col row).congr (fun p=>by dsimp only;rw [cut_right];simp only [decide_eq_true_eq])

theorem last_inside:Computes raw (fun p=>[decide (p.endpoint.query.second∈p.cut.S)]):=
  table_read (fun p:Found=>p.endpoint.query.graph.n) (fun p x=>decide (x∈p.cut.S))
    (fun p=>p.endpoint.query.second) (copy raw).computes.second.second.second mask_file

theorem direction:Computes raw (fun p=>[p.endpoint.query.graph.edge p.cut.u.val p.cut.v.val]):=
  GraphFile.read_edge raw (fun p=>p.endpoint.query.graph) (copy raw).computes.second.first
    (fun p=>p.cut.u.val) (fun p=>p.cut.v.val) left_file right_file

end Found
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Found.mask_file
#print axioms Paper7.PermissionBridgeOrdinary.Found.direction
