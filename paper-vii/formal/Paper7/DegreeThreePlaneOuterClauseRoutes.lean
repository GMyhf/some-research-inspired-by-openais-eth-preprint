import Paper7.DegreeThreePlaneOuterVariableRoutes

/-! The physical private-bend paths enter and leave the exact two
endpoints of the clause signal named by the source incidence table.
The right-hand rail address is the original clause/literal slot. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)

theorem clause_base (c:Fin m) (j:Fin 12):rclause T c (Clause.Figure.node (.inl (Clause.Figure.base j)))=assign T live (.base (Base.clause c j)):=by
  fin_cases j <;>rfl

private theorem halfTag (t:Fin 3) (r:Fin 4):rtg (Clause.Figure.node (.inl (Clause.Figure.half t r)))=.cell ⟨12+4*t.val+r.val,by have:=t.isLt;have:=r.isLt;omega⟩:=by
  fin_cases t <;>fin_cases r <;>rfl
private theorem portTag (t:Fin 3) (r:Fin 4):rtg (Clause.Figure.node (.inl (Clause.Figure.seam t r)))=.pin t r:=by
  fin_cases t <;>fin_cases r <;>rfl

theorem clause_half (i:Fin (3*m)) (r:Fin 4):rclause T (occurrence T i).1 (Clause.Figure.node (.inl (Clause.Figure.half (occurrence T i).2 r)))=bHalf T i r:=by
  rw [rclause,halfTag];rfl

theorem clause_port (i:Fin (3*m)) (r:Fin 4):rclause T (occurrence T i).1 (Clause.Figure.node (.inl (Clause.Figure.seam (occurrence T i).2 r)))=
    assign T live (.pin (Fin.last (K T+1)) (dest T i) r):=by
  rw [rclause,portTag,dest_row];rfl

theorem signal_dst (c:Fin m) (t:Fin 3):(Base.graph n m).dst (Base.clauseSignal c t)=Base.clause c ⟨2*t.val+1,by have:=t.isLt;omega⟩:=by
  fin_cases t
  · rfl
  · change Base.next (fun _=>0) (Base.clause c 2)=Base.clause c 3
    rw [Base.clause_at _ c _ (by decide)];rfl
  · change Base.next (fun _=>0) (Base.clause c 4)=Base.clause c 5
    rw [Base.clause_at _ c _ (by decide)];rfl

theorem clause_enter (i:Fin (3*m)):Nonempty (Way T
    (assign T live (.base ((Base.graph n m).src (Base.clauseSignal (occurrence T i).1 (occurrence T i).2)))) (assign T live (.half true i 0))):=by
  have h:=clause_of_edge T (occurrence T i).1 (Clause.Figure.signal (occurrence T i).2).1
  rw [clause_base T live,clause_half] at h;rw [Base.clause_signal_source];exact h

theorem clause_leave (i:Fin (3*m)):Nonempty (Way T (assign T live (.half true i 3))
    (assign T live (.base ((Base.graph n m).dst (Base.clauseSignal (occurrence T i).1 (occurrence T i).2))))):=by
  have h:=clause_of_edge T (occurrence T i).1 (Clause.Figure.signal (occurrence T i).2).2
  rw [clause_base T live,clause_half] at h;rw [signal_dst];exact h

theorem right_flank (i:Fin (3*m)) (j:Fin 3):Nonempty (Way T (bHalf T i (halfArc true j).1) (bHalf T i (halfArc true j).2)):=by
  let t:=(occurrence T i).2
  have h:Clause.Figure.edge (Clause.Figure.half t (halfArc true j).1) (Clause.Figure.half t (halfArc true j).2):=by
    fin_cases j
    · exact (Clause.Figure.halfLadder t).1
    · exact (Clause.Figure.halfLadder t).2.1
    · exact (Clause.Figure.halfLadder t).2.2
  exact (by simpa only [t,clause_half] using clause_of_edge T (occurrence T i).1 h)

theorem right_rail (i:Fin (3*m)) (r:Fin 4):
    let ends:=dir r (Site.pin (Fin.last (K T+1)) (dest T i) r) (Site.half true i r)
    Nonempty (Way T (assign T live ends.1) (assign T live ends.2)):=by
  have h:=(Clause.Figure.pins (occurrence T i).2 r).2
  by_cases even:r.val%2=0
  · rw [if_pos even] at h;simp only [dir,if_pos even]
    have way:=clause_of_edge T (occurrence T i).1 h
    rw [clause_half,clause_port T live] at way;exact way
  · rw [if_neg even] at h;simp only [dir,if_neg even]
    have way:=clause_of_edge T (occurrence T i).1 h
    rw [clause_half,clause_port T live] at way;exact way
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.clause_enter
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.right_rail
