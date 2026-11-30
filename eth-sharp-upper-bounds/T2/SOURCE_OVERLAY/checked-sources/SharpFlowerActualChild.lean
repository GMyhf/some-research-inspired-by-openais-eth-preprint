import SharpFlowerOptimalChild
import SharpFlowerOptimalPrepared
import Paper7.MainSparseInsertion

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

/-- The actual child lists used for bitmap production are exactly the
two source normalized clauses on the rank of the real report. The
source branch is independent of remaining numeric tie ordering. -/
theorem PreparedRank.children_are_source {k : ℕ} (x : PreparedRank k) (split : x.winner.branch) :
    let w := WinnerRaw.ofWinner x.winner split x.current.vars rfl
    let e := actualLitEquiv x.current.vars
    let F := transportForm x.scan e
    let p := (x.winner.digits.target, transportClause e (heart k x.winner.hearth))
    relabelRows w.childExport.left = child F p false ∧
      relabelRows w.childExport.right = child F p true := by
  intro w e F p
  let a:=w.data.scan
  let q:=w.data.request
  have la : relabelRows w.childExport.left = minimal (relabelRows (a.acc false a.rows.length)) :=
    relabel_minimal (a.acc false a.rows.length) w.positive_pair.1
  have ra : relabelRows w.childExport.right = minimal (relabelRows (a.acc true a.rows.length)) :=
    relabel_minimal (a.acc true a.rows.length) w.positive_pair.2
  have lb := raw_left_relabel q w.data.rows w.data.positive w.data.target
  have rb := raw_right_relabel q w.data.rows w.data.positive w.data.target
  change relabelRows (a.acc false a.rows.length) =
    insert p.2 (remaining F p.1 p.2) at lb
  change relabelRows (a.acc true a.rows.length) =
    remaining F p.1 p.2 ∪ petals F p.1 p.2 ∪ units p.2 at rb
  constructor
  · rw [left_eq,Paper7.MainSparse.left]
    exact la.trans (congrArg minimal lb)
  · rw [right_eq,Paper7.MainSparse.right]
    exact ra.trans (congrArg minimal rb)

#print axioms PreparedRank.children_are_source
end ETHSharpOuter.SparseDfs.Flower

