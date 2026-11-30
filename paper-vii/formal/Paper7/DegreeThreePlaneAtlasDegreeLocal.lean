import Paper7.DegreeThreePlaneAtlasDegreeOwner

/-! Local vertex identifiers and the suppression test agree with the
actual common drawing. Distinct endpoints on one chart cannot be
identified by applying its placement in the union. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)

private theorem variable_points:Function.Injective Variable.point:=by decide
private theorem clause_points:Function.Injective Clause.Figure.point:=by decide
set_option maxRecDepth 16000 in
private theorem switch_points:Function.Injective SwapTile.point:=by decide
private theorem rail_points:Function.Injective Rails.point:=by decide

theorem lvar_inj (i:Fin (3*m)):Function.Injective (lvar T i):=by
  intro x y eq
  apply variable_points
  apply cancel (0,100+400*(i.rev.val:ℤ))
  rw [←lvar_pos,←lvar_pos,eq]
theorem rclause_inj (c:Fin m):Function.Injective (rclause T c):=by
  intro x y eq
  apply clause_points
  apply cancel (180+(Strip.width T:ℤ),100+1200*(c.val:ℤ))
  rw [←rclause_pos,←rclause_pos,eq]
theorem swap_inj (c:Fin (K T)):Function.Injective (swapAt T c (row T c) (room T c)):=by
  intro x y eq
  apply switch_points
  apply cancel (180+900*(c.val:ℤ),100+400*(row T c:ℤ))
  rw [←swap_pos T c _ _ (placed T c),←swap_pos T c _ _ (placed T c),eq]
theorem rail_inj (c:Fin (K T+1)) (r:Fin (3*m)):Function.Injective (railAt T c r):=by
  intro x y eq
  apply rail_points
  apply cancel (180+900*(c.val:ℤ),100+400*(r.val:ℤ))
  rw [←rail_pos,←rail_pos,eq]
private def bottomNumber:Name T→ℕ| .left _=>0| .lower false=>1| .lower true=>2| .right _=>3| _=>4
private def topNumber:Name T→ℕ| .right _=>0| .upper j=>j.val+1| .left _=>6| _=>7
theorem bottom_inj:Function.Injective (bottomAt T):=by
  have tag (x:Fin 4):bottomNumber T (bottomAt T x)=x.val:=by fin_cases x <;>rfl
  intro x y eq;exact Fin.ext ((tag x).symm.trans ((congrArg (bottomNumber T) eq).trans (tag y)))
theorem top_inj:Function.Injective (topAt T):=by
  have tag (x:Fin 7):topNumber T (topAt T x)=x.val:=by fin_cases x <;>rfl
  intro x y eq;exact Fin.ext ((tag x).symm.trans ((congrArg (topNumber T) eq).trans (tag y)))

theorem var_temp (i:Fin (3*m)) (v:Fin 16) (h:temp T (lvar T i v)):
    localLeft (decide (first T i)) (decide (last_ T i)) (ltg v)=true:=by
  change temp T (leftAt T i (ltg v)) at h
  generalize ltg v=z at h ⊢
  cases z with
  | cell u=>fin_cases u <;>simp_all [leftAt,temp,localLeft]
  | cut=>rfl
  | pin=>rfl
theorem clause_temp (c:Fin m) (v:Fin 46) (h:temp T (rclause T c v)):localRight (rtg v)=true:=by
  change temp T (rightAt T c (rtg v)) at h
  generalize rtg v=z at h ⊢
  cases z with
  | cell u=>exact decide_eq_true h
  | cut=>rfl
  | pin=>rfl

theorem swap_temp (c:Fin (K T)) (v:Fin 80) (h:temp T (swapAt T c (row T c) (room T c) v)):
    localSwap v=true:=by
  apply decide_eq_true
  by_cases early:v.val<16
  · exact .inl early
  · rw [swapAt,dif_neg early] at h;change 40≤v.val-16 at h;exact .inr (by omega)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree.swap_inj
