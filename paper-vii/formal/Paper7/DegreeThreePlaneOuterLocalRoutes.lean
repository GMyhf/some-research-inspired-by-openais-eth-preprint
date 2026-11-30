import Paper7.DegreeThreePlaneOuterPrimitives
import Paper7.DegreeThreePlaneOuterEdgePath

/-! An entire edge of a measured three-literal clause or exchange
cell follows its actual segments in order. Each original local bend
is an individually named temporary point in the all-panel atlas. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m)
private def ghost:RTag→Bool|.cell v=>decide (24≤v.val)|_=>false
private theorem clause_ghost:∀(e:Clause.Figure.E)(i:Fin (Clause.Figure.bends e)),
    ghost (rtg (Clause.Figure.node (.inr ⟨e,i⟩)))=true:=by decide

private theorem clause_temporary (c:Fin m) (e:Clause.Figure.E) (i:Fin (Clause.Figure.bends e)):
    temp T (rclause T c (Clause.Figure.node (.inr ⟨e,i⟩))):=by
  have h:=clause_ghost e i
  unfold rclause
  cases eq:rtg (Clause.Figure.node (.inr ⟨e,i⟩)) with
  | cell j=>rw [eq] at h;change 24≤j.val;exact of_decide_eq_true h
  | cut b=>rw [eq] at h;contradiction
  | pin t r=>rw [eq] at h;contradiction

def clause_path (c:Fin m) (e:Clause.Figure.E):Corridor.Path (Adj T) (temp T)
    (rclause T c (Clause.Figure.node (.inl (Clause.Figure.graph.src e)))) (rclause T c (Clause.Figure.node (.inl (Clause.Figure.graph.dst e)))):=by
  apply Corridor.through Clause.Figure.graph Clause.Figure.bends (rclause T c∘Clause.Figure.node) _ (clause_temporary T c) e
  intro i
  exact ⟨.clause c (Clause.Figure.segment i),congrArg (rclause T c) (Clause.Figure.ends i).1,congrArg (rclause T c) (Clause.Figure.ends i).2⟩

theorem clause_of_edge (c:Fin m) {a b:Clause.Figure.V} (edge:Clause.Figure.edge a b):Nonempty (Corridor.Path (Adj T) (temp T)
    (rclause T c (Clause.Figure.node (.inl a))) (rclause T c (Clause.Figure.node (.inl b)))):=by
  obtain ⟨e,rfl,rfl⟩:=edge;exact ⟨clause_path T c e⟩

set_option maxRecDepth 16000 in
private theorem swap_ghost:∀(e:Fin 68)(i:Fin (SwapTile.bends e)),56≤(SwapTile.position (.inr ⟨e,i⟩)).val:=by decide

def swap_path (c:Fin (K T)) (lo:ℕ) (room_:lo+2≤3*m) (placed:(Board.source T)[c.val]=.swap lo room_) (e:Fin 68):
    Corridor.Path (Adj T) (temp T) (swapAt T c lo room_ (SwapTile.position (.inl (SwapTile.graph.src e))))
      (swapAt T c lo room_ (SwapTile.position (.inl (SwapTile.graph.dst e)))):=by
  have rc:row T c=lo:=by unfold row;rw [placed];rfl
  subst lo
  apply Corridor.through SwapTile.graph SwapTile.bends (swapAt T c (row T c) (room T c)∘SwapTile.position) _ _ e
  · intro i
    exact ⟨.swap c (SwapTile.number i),congrArg (swapAt T c (row T c) _) (SwapTile.ends i).1,
      congrArg (swapAt T c (row T c) _) (SwapTile.ends i).2⟩
  · intro a j;have bound:=swap_ghost a j
    change temp T (swapAt T c _ _ (SwapTile.position (.inr ⟨a,j⟩)))
    rw [swapAt,dif_neg (by omega)]
    change 40≤(SwapTile.position (.inr ⟨a,j⟩)).val-16;omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.clause_of_edge
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.swap_path
