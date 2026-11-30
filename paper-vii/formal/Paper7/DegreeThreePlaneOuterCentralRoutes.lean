import Paper7.DegreeThreePlaneOuterAssignment
import Paper7.DegreeThreePlaneOuterLocalRoutes

/-! A straight rail and all 68 true switch arcs represent the actual
skeleton step at their precise source and destination site. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)

theorem straight_step (c:Fin (K T+1)) (row:Fin (3*m)) (r:Fin 4) (ok:disjointRow T c row):
    let e:=dir r (Site.pin c.castSucc row r) (Site.pin c.succ row r)
    Adj T (assign T live e.1) (assign T live e.2):=by
  fin_cases r
  · exact ⟨.rail c row ok 0,rfl,rfl⟩
  · exact ⟨.rail c row ok 1,rfl,rfl⟩
  · exact ⟨.rail c row ok 2,rfl,rfl⟩
  · exact ⟨.rail c row ok 3,rfl,rfl⟩

theorem swap_name (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (v:Fin 56):
    swapAt T c lo room (SwapTile.position (.inl v))=assign T live (swapSite c lo room v):=by
  have conv:SwapTile.position (.inl v)=v.castLE (by decide):=by
    apply Fin.ext;exact Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (by decide))
  rw [conv];unfold swapAt swapSite;simp only [Fin.coe_castLE]
  split_ifs <;>rfl

theorem switch_step (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (placed:(Board.source T)[c.val]=.swap lo room) (e:Fin 68):
    Nonempty (Corridor.Path (Adj T) (temp T) (assign T live (swapSite c lo room (SwapTile.graph.src e))) (assign T live (swapSite c lo room (SwapTile.graph.dst e)))):=by
  rw [←swap_name T live,←swap_name T live];exact ⟨swap_path T c lo room placed e⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.switch_step
