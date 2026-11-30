import Paper7.AlgebraBridgeOrdinaryChildren

/-! A physical node reply either finishes with an exact tagged value
or prints both real child endpoint files. The branch is selected from
the measured last-endpoint membership and the actual bridge direction. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

inductive Action where
  | finish:Option ℕ→Action
  | fork:Endpoint→Endpoint→Action

def Action.word (N:ℕ):Action→Word
  | .finish o=>false::reply (width N) o
  | .fork l r=>true::pair l.raw r.raw

namespace Found
def branch (p:Found):Action:=
  if h:p.endpoint.query.second∈p.cut.S then .finish (some 0)
  else
    let q:Splitting:=⟨p,h⟩
    if p.endpoint.query.graph.edge p.cut.u.val p.cut.v.val then
      .fork q.left.child q.right.child
    else .finish (some 0)

theorem branch_file:Computes raw (fun p=>Action.word p.endpoint.total p.branch):=by
  let b:=fun p:Found=>decide (p.endpoint.query.second∈p.cut.S)
  let L:Type:={p:Found//b p=false}
  let R:Type:={p:Found//b p=true}
  let ls:=raw∘Subtype.val (p:=fun p=>b p=false)
  let rs:=raw∘Subtype.val (p:=fun p=>b p=true)
  have no:Computes ls (fun p=>Action.word p.val.endpoint.total p.val.branch):=by
    let job:=fun p:L=>(⟨p.val,of_decide_eq_false p.property⟩:Splitting)
    have children:Computes ls (fun p=>true::pair (job p).left.child.raw (job p).right.child.raw):=
      ((constant ls [true]).computes.append (Splitting.original.reindex job)).congr (fun _=>rfl)
    have zero:Computes ls (fun p=>false::reply (width p.val.endpoint.total) (some 0)):=
      ((constant ls [false]).computes.append (Endpoint.zero_reply.reindex (fun p:L=>p.val.endpoint))).congr (fun _=>rfl)
    apply (Loops.choose (direction.reindex Subtype.val) children zero).congr
    intro p
    have outside:p.val.endpoint.query.second∉p.val.cut.S:=of_decide_eq_false p.property
    unfold branch
    rw [dif_neg outside]
    split_ifs <;>rfl
  have yes:Computes rs (fun p=>Action.word p.val.endpoint.total p.val.branch):=by
    apply ((constant rs [false]).computes.append
      (Endpoint.zero_reply.reindex (fun p:R=>p.val.endpoint))).congr
    intro p
    have inside:p.val.endpoint.query.second∈p.val.cut.S:=of_decide_eq_true p.property
    unfold branch
    rw [dif_pos inside]
    rfl
  exact cases_file raw _ b last_inside no yes

end Found
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Found.branch_file
