import Paper7.DegreeThreePlaneOuterPrimitives

/-! Each primitive atlas arc is an actual directed closed real segment
of the assembled sheet, including every private segment inside all
exchanges. The point and direction are preserved. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer PlaneCross
variable {n m:ℕ} (T:ExactTable n m)

private theorem namedSwaps {I:Type} {q:ℕ} (rank:I→ℕ) (xs:List I) (room:xs.length≤q) (c:Board.Column q)
    (h:c∈Board.columns q rank xs room):∃lo,∃z:lo+2≤q,c=.swap lo z:=by
  induction xs with
  | nil=>cases h
  | cons i xs ih=>
    rcases List.mem_append.mp h with old|new
    · exact ih _ old
    · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp new;exact ⟨_,_,rfl⟩

theorem column_eq (c:Fin (K T)):(Board.source T)[c.val]=.swap (row T c) (room T c):=by
  obtain ⟨lo,h,eq⟩:=namedSwaps Occurrence.target (Occurrence.route T) (Occurrence.length_ T).le ((Board.source T)[c.val]) (List.getElem_mem c.isLt)
  have r:row T c=lo:=by unfold row;rw [eq];rfl
  simpa only [r] using eq

private theorem edgeCap:∀e:Fin 92,SwapTile.edgeAt e<68:=by decide
private def ownerEdge (e:Fin 92):Fin 68:=⟨SwapTile.edgeAt e,edgeCap e⟩
private theorem pieceCap:∀e:Fin 92,SwapTile.edgeWhich e<SwapTile.bends (ownerEdge e)+1:=by decide
private def part (e:Fin 92):Arc SwapTile.bends:=⟨ownerEdge e,⟨SwapTile.edgeWhich e,pieceCap e⟩⟩
private theorem enumerated:∀e:Fin 92,SwapTile.number (part e)=e:=by decide
private theorem local_swap (e:Fin 92):Swap.box.mesh.segment (SwapTile.point (SwapTile.segments.src e)) (SwapTile.point (SwapTile.segments.dst e)):=by
  have h:=SwapTile.ends (part e);rw [enumerated] at h
  exact ⟨part e,congrArg SwapTile.point h.1.symm,congrArg SwapTile.point h.2.symm⟩

theorem physical (e:Primitive T):(Frame.sheet T).mesh.segment (position T e.src) (position T e.dst):=by
  cases e with
  | var i e=>
    change (Frame.sheet T).mesh.segment (position T (lvar T i ((varGraph T i).src e))) (position T (lvar T i ((varGraph T i).dst e)))
    rw [lvar_pos,lvar_pos];exact Frame.variable_in T i _ _ ⟨e,rfl,rfl⟩
  | clause c e=>
    change (Frame.sheet T).mesh.segment (position T (rclause T c (Clause.Figure.segments.src e))) (position T (rclause T c (Clause.Figure.segments.dst e)))
    rw [rclause_pos,rclause_pos];exact Frame.clause_in T c _ _ ⟨e,rfl,rfl⟩
  | swap c e=>
    change (Frame.sheet T).mesh.segment (position T (swapAt T c (row T c) (room T c) (SwapTile.segments.src e))) (position T (swapAt T c (row T c) (room T c) (SwapTile.segments.dst e)))
    have h:=column_eq T c;rw [swap_pos T c _ _ h,swap_pos T c _ _ h];exact Frame.swap_in T c _ _ h _ _ (local_swap e)
  | rail c r ok e=>
    change (Frame.sheet T).mesh.segment (position T (railAt T c r (Rails.graph.src e))) (position T (railAt T c r (Rails.graph.dst e)))
    rw [rail_pos,rail_pos];exact Frame.rail_in T c r ok _ _ ⟨e,rfl,rfl⟩
  | low e=>
    change (Frame.sheet T).mesh.segment (position T (bottomAt T ((Cap.chain 3).src e))) (position T (bottomAt T ((Cap.chain 3).dst e)))
    rw [bottom_pos,bottom_pos]
    have h:=Frame.lower_in T _ _ (show (Cap.lowerBox (Strip.width T) _).mesh.segment _ _ from ⟨e,rfl,rfl⟩)
    simpa only [move,zero_add] using h
  | high e=>
    change (Frame.sheet T).mesh.segment (position T (topAt T ((Cap.chain 6).src e))) (position T (topAt T ((Cap.chain 6).dst e)))
    rw [top_pos,top_pos];exact Frame.upper_in T _ _ ⟨e,rfl,rfl⟩

theorem placed {a b:Name T} (h:Adj T a b):(Frame.sheet T).mesh.segment (position T a) (position T b):=by
  obtain ⟨e,rfl,rfl⟩:=h;exact physical T e
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.physical
