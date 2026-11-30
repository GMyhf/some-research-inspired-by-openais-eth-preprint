import Paper7.AlgebraBridgeOrdinaryCut

/-! The two genuine bridge children are printed with their original
global width, actual compact adjacency matrices and measured endpoint
ranks. Both positive sizes sum to the parent size. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

structure Splitting extends Found where
  outside:endpoint.query.second∉toFound.cut.S

namespace Splitting
def raw (p:Splitting):Word:=p.endpoint.raw
def leftSelection (p:Splitting):Selection:=
  ⟨p.endpoint.query.graph,Found.positive p.toFound,fun x=>decide (x∈p.toFound.cut.S)⟩
def rightSelection (p:Splitting):Selection:=
  ⟨p.endpoint.query.graph,Found.positive p.toFound,fun x=>decide (x∉p.toFound.cut.S)⟩

theorem left_members (p:Splitting):p.leftSelection.mask.members=p.toFound.cut.S:=by
  ext x
  simp only [leftSelection,Selection.mask,Mask.members,Finset.mem_filter,Finset.mem_univ,
    true_and,decide_eq_true_eq]

theorem right_members (p:Splitting):p.rightSelection.mask.members=p.toFound.cut.Sᶜ:=by
  ext x
  simp only [rightSelection,Selection.mask,Mask.members,Finset.mem_filter,Finset.mem_univ,
    true_and,decide_eq_true_eq,Finset.mem_compl]

def left (p:Splitting):Subproblem where
  selection:=p.leftSelection
  first:=p.endpoint.query.first
  second:=p.toFound.cut.u.val
  first_in:=by rw [left_members];exact p.toFound.cut.start
  second_in:=by rw [left_members];exact p.toFound.cut.u.property
  total:=p.endpoint.total
  bounded:=p.endpoint.bounded

def right (p:Splitting):Subproblem where
  selection:=p.rightSelection
  first:=p.toFound.cut.v.val
  second:=p.endpoint.query.second
  first_in:=by rw [right_members];exact Finset.mem_compl.mpr p.toFound.cut.v.property
  second_in:=by rw [right_members];exact Finset.mem_compl.mpr p.outside
  total:=p.endpoint.total
  bounded:=p.endpoint.bounded

theorem left_source:Computes raw (fun p=>p.left.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have mask:=Found.mask_file.reindex Splitting.toFound
  have end_:=Found.left_file.reindex Splitting.toFound
  exact src.first.both ((src.second.first.both mask).both (src.second.second.first.both end_))

theorem right_source:Computes raw (fun p=>p.right.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have mask:=Found.mask_file.reindex Splitting.toFound
  have opposite:Computes raw (fun p=>table (fun x=>decide (x∉p.toFound.cut.S))):=by
    apply (mask.then_ (flipped_table (fun p:Splitting=>p.endpoint.query.graph.n)
      (fun p x=>decide (x∈p.toFound.cut.S))).computes).congr
    intro p
    apply congrArg table
    funext x
    simp
  have start:=Found.right_file.reindex Splitting.toFound
  exact src.first.both ((src.second.first.both opposite).both (start.both src.second.second.second))

theorem original:Computes raw (fun p=>pair p.left.child.raw p.right.child.raw):=
  (left_source.then_ (Subproblem.original.reindex left)).both
    (right_source.then_ (Subproblem.original.reindex right))

theorem sizes (p:Splitting):
    p.left.child.query.graph.n+p.right.child.query.graph.n=p.endpoint.query.graph.n:=by
  change p.leftSelection.mask.members.card+p.rightSelection.mask.members.card=p.endpoint.query.graph.n
  rw [left_members,right_members,Finset.card_add_card_compl]
  exact Fintype.card_fin _

theorem left_positive (p:Splitting):0<p.left.child.query.graph.n:=by
  change 0<p.leftSelection.mask.members.card
  rw [left_members]
  exact Finset.card_pos.mpr ⟨p.toFound.cut.u.val,p.toFound.cut.u.property⟩

theorem right_positive (p:Splitting):0<p.right.child.query.graph.n:=by
  change 0<p.rightSelection.mask.members.card
  rw [right_members]
  exact Finset.card_pos.mpr ⟨p.toFound.cut.v.val,Finset.mem_compl.mpr p.toFound.cut.v.property⟩

theorem smaller (p:Splitting):p.left.child.query.graph.n<p.endpoint.query.graph.n ∧
    p.right.child.query.graph.n<p.endpoint.query.graph.n:=by
  have sum:=p.sizes
  have l:=p.left_positive
  have r:=p.right_positive
  omega

end Splitting
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Splitting.original
#print axioms Paper7.PermissionBridgeOrdinary.Splitting.smaller
