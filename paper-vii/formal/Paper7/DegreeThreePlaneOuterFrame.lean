import Paper7.DegreeThreePlaneOuterStrip
import Paper7.DegreeThreePlaneOuterCaps
import Paper7.DegreeThreePlaneOuterClauseFigure
import Paper7.DegreeThreePlaneOuterGroups

/-! The complete measured rectangular arrangement determined by the
source table. Both exterior sleeves, all consecutive variable groups,
every three-literal clause, and every true exchange have assigned
integer translations in this one real plane. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Frame
open Mesh Mesh.Outer Mesh.Layout
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)

def varPiece (i:Fin (3*m)):Box 180 400:=Variable.box (decide (first T i)) (decide (last_ T i))
def leftBank:Box 180 (Strip.height m):=Box.rows (3*m) (fun r=>varPiece T r.rev)
def rightBank (m:ℕ):Box 200 (Strip.height m):=(Box.rows m (fun _=>Clause.Figure.box)).reframe rfl (by unfold Strip.height;omega)
def body:Box (Strip.width T+380) (Strip.height m):=(((leftBank T).side (Strip.box T)).side (rightBank m)).reframe (by omega) rfl
private theorem width_:900≤Strip.width T:=by unfold Strip.width;omega

def sheet:Box (Strip.width T+380) (100+Strip.height m+100):=
  ((Cap.lowerBox (Strip.width T) (width_ T)).stack (body T)).stack (Cap.upperBox (Strip.width T) (width_ T))

theorem body_in:Includes (sheet T).mesh (body T).mesh (0,100):=by
  let lo:=Cap.lowerBox (Strip.width T) (width_ T)
  let hi:=Cap.upperBox (Strip.width T) (width_ T)
  exact (by simpa only [move,zero_add] using (Box.stack_lower (lo.stack (body T)) hi).comp (Box.stack_upper lo (body T)))

theorem leftBank_in:Includes (sheet T).mesh (leftBank T).mesh (0,100):=by
  have h:=(Box.side_left ((leftBank T).side (Strip.box T)) (rightBank m)).comp (Box.side_left (leftBank T) (Strip.box T))
  exact (by simpa only [move,zero_add,add_zero] using (body_in T).comp h)
theorem strip_in:Includes (sheet T).mesh (Strip.box T).mesh (180,100):=by
  have h:=(Box.side_left ((leftBank T).side (Strip.box T)) (rightBank m)).comp (Box.side_right (leftBank T) (Strip.box T))
  exact (by simpa only [move,zero_add,add_zero] using (body_in T).comp h)
theorem rightBank_in:Includes (sheet T).mesh (rightBank m).mesh (180+(Strip.width T:ℤ),100):=by
  have h:=Box.side_right ((leftBank T).side (Strip.box T)) (rightBank m)
  simpa only [move,zero_add,add_zero,Nat.cast_add,Nat.cast_ofNat] using (body_in T).comp h

theorem variable_in (i:Fin (3*m)):Includes (sheet T).mesh (varPiece T i).mesh (0,100+400*(i.rev.val:ℤ)):=by
  have r:=Box.row (3*m) (fun r=>varPiece T r.rev) i.rev
  rw [Fin.rev_rev] at r
  simpa only [move,zero_add,Nat.cast_mul,Nat.cast_ofNat] using (leftBank_in T).comp r

theorem clause_in (i:Fin m):Includes (sheet T).mesh Clause.Figure.box.mesh (180+(Strip.width T:ℤ),100+1200*(i.val:ℤ)):=by
  have r:=Box.row m (fun _=>Clause.Figure.box) i
  simpa only [move,add_zero,Nat.cast_mul,Nat.cast_ofNat] using (rightBank_in T).comp r

theorem lower_in:Includes (sheet T).mesh (Cap.lowerBox (Strip.width T) (width_ T)).mesh (0,0):=by
  let lo:=Cap.lowerBox (Strip.width T) (width_ T);let hi:=Cap.upperBox (Strip.width T) (width_ T)
  simpa only [move,zero_add] using (Box.stack_lower (lo.stack (body T)) hi).comp (Box.stack_lower lo (body T))
theorem upper_in:Includes (sheet T).mesh (Cap.upperBox (Strip.width T) (width_ T)).mesh (0,100+(Strip.height m:ℤ)):=by
  let lo:=Cap.lowerBox (Strip.width T) (width_ T);let hi:=Cap.upperBox (Strip.width T) (width_ T)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using Box.stack_upper (lo.stack (body T)) hi

theorem swap_in (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (eq:(Board.source T)[c.val]=.swap lo room):
    Includes (sheet T).mesh Swap.box.mesh (180+900*(c.val:ℤ),100+400*(lo:ℤ)):=by
  simpa only [move,Nat.cast_mul,Nat.cast_ofNat] using (strip_in T).comp (Strip.placed T c lo room eq)

theorem rail_in (c:Fin (K T+1)) (r:Fin (3*m)) (ok:disjointRow T c r):
    Includes (sheet T).mesh Rails.box.mesh (180+900*(c.val:ℤ),100+400*(r.val:ℤ)):=by
  simpa only [move,Nat.cast_mul,Nat.cast_ofNat] using (strip_in T).comp (Strip.straight T c r ok)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Frame
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Frame.variable_in
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Frame.clause_in
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Frame.swap_in
