import Paper7.DegreeThreePlaneAtlasFixedCaps
import Paper7.DegreeThreePlaneOuterLocalRoutes

/-! Every surviving edge of the twelve-vertex clause follows its actual
private panel segments. The two tube ends lead into the neighbouring panels. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m)
def cell (c:Fin m) (i:Fin 12):Name T:=.right (.cell c (i.castLE (by decide)))
def knot (c:Fin m) (i:Clause.Figure.V):Name T:=rclause T c (Clause.Figure.node (.inl i))
theorem node_base (c:Fin m) (i:Fin 12):knot T c (Clause.Figure.base i)=cell T c i:=by
  change rightAt T c (rtg ⟨i.val,_⟩)=_
  rw [rtg,dif_pos (show i.val<24 by have:=i.isLt;omega)]
  rfl
theorem node_in (c:Fin m):knot T c 36=.right (.join c.castSucc):=rfl
theorem node_out (c:Fin m):knot T c 37=.right (.join c.succ):=rfl
theorem main_ (c:Fin m) (i:Fin 12) (h₂:i≠2) (h₄:i≠4) (last_:i≠5):
    Reach T (cell T c i) (cell T c (Base.clauseNext 0 i)):=by
  rw [←node_base,←node_base]
  exact clause_of_edge T c (Clause.Figure.keptMain i h₂ h₄ last_)
theorem alt (c:Fin m) (j:Fin 6) (nz:j≠0):
    Reach T (cell T c (Base.altSource j)) (cell T c (Base.altTarget j)):=by
  rw [←node_base,←node_base]
  exact clause_of_edge T c (Clause.Figure.keptAlt j nz)
theorem opening (c:Fin m):Reach T (.right (.join c.castSucc)) (cell T c 0):=by
  rw [←node_in,←node_base]
  exact clause_of_edge T c Clause.Figure.sleeves.1
theorem closing (c:Fin m):Reach T (cell T c 5) (.right (.join c.succ)):=by
  rw [←node_base,←node_out]
  exact clause_of_edge T c Clause.Figure.sleeves.2.1
theorem clause_next {c d:Fin m} (next:c.val+1=d.val):Reach T (cell T c 5) (cell T d 0):=by
  have eq:c.succ=d.castSucc:=Fin.ext next
  have h:=closing T c;rw [eq] at h
  exact join T h (opening T d) trivial
theorem clause_last (c:Fin m) (last_:c.val+1=m):Reach T (cell T c 5) (.upper 1):=by
  have eq:c.succ=Fin.last m:=Fin.ext last_
  have h:=closing T c;rw [eq] at h
  exact join T h (top_in T) trivial
theorem first_clause (live:T.Live) (v:Fin n) (lastv:v.val+1=n) (hm:0<m):
    Reach T (back T (bottom T live v)) (cell T ⟨0,hm⟩ 0):=by
  exact join T (bottom_link T live v lastv) (opening T ⟨0,hm⟩) trivial
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed.clause_next

