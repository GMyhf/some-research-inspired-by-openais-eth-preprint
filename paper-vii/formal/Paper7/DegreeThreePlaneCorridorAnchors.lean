import Paper7.DegreeThreePlaneCorridorPins
import Paper7.DegreeThreePlaneRealizationConnections

/-! The computed row before and after a meeting is exactly the physical
pin of its 68-arc swap tile. Thus its two permanent hub vertices attach
to the computed seam track by actual directed edges. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross Mesh Realization
open scoped Classical
variable {p:PlaneCross.Address.Input}

theorem wire_step_event (e:Event p) (w:Time p):
    wireHeight p ((column p e).val+1) w=swapRow (lo p e.1 e.2) (wireHeight p (column p e).val w):=by
  unfold wireHeight
  rw [height_step]
  change action (Board.source p.T)[((frame p e.1).columns e.2).val] _=_
  rw [placed];rfl

theorem before_meeting (e:Event p) (w:Time p) (meet:meets p (column p e) w):
    wireHeight p (column p e).val w=((lo p e.1 e.2+Anchor.level (oldSide p (column p e) w) false:ℕ):ℤ):=by
  rcases (meets_column p e w).mp meet with eq_|eq_ <;>subst w
  · rw [side_new]
    change wireHeight p (column p e).val (newWire p e)=((lo p e.1 e.2+0:ℕ):ℤ)
    simpa only [Nat.add_zero] using height_new e
  · rw [side_old]
    change wireHeight p (column p e).val (oldWire p e)=((lo p e.1 e.2+1:ℕ):ℤ)
    simpa only [Nat.cast_add,Nat.cast_one] using height_old e

theorem after_meeting (e:Event p) (w:Time p) (meet:meets p (column p e) w):
    wireHeight p ((column p e).val+1) w=((lo p e.1 e.2+Anchor.level (oldSide p (column p e) w) true:ℕ):ℤ):=by
  rw [wire_step_event]
  rcases (meets_column p e w).mp meet with eq_|eq_ <;>subst w
  · rw [side_new,height_new]
    simp [swapRow,Anchor.level]
  · rw [side_old,height_old]
    simp [swapRow,Anchor.level]

def cut (p:PlaneCross.Address.Input) (c:Col p) (right:Bool):Fin (K p.T+2):=
  ⟨c.val+(if right then 1 else 0),by have:=c.isLt;split_ifs <;>omega⟩

def trackedPin (p:PlaneCross.Address.Input) (c:Col p) (w:Time p) (right:Bool) (r:Fin 4):Bank p:=
  .pin (cut p c right) (wireRow p (cut p c right).val w) r

theorem anchor_pin (e:Event p) (w:Time p) (meet:meets p (column p e) w) (right:Bool) (r:Fin 4):
    Anchor.pin p.T (column p e) (lo p e.1 e.2) (room e.1 e.2) (oldSide p (column p e) w) right r=
      trackedPin p (column p e) w right r:=by
  unfold Anchor.pin trackedPin
  congr 1
  apply Fin.ext
  have eq_:wireHeight p (cut p (column p e) right).val w=
      ((lo p e.1 e.2+Anchor.level (oldSide p (column p e) w) right:ℕ):ℤ):=by
    cases right
    · exact before_meeting e w meet
    · exact after_meeting e w meet
  rw [←wireRow_val] at eq_
  exact_mod_cast eq_.symm

theorem inlet (c:Col p) (w:Time p) (meet:meets p c w) (r:Fin 4):
    Step p.T (dir r (trackedPin p c w false r) (anchor p c w false r)).1
      (dir r (trackedPin p c w false r) (anchor p c w false r)).2:=by
  obtain ⟨e,rfl⟩:=(events p).surjective c
  have h:=Anchor.attached p.T (column p e) (lo p e.1 e.2) (room e.1 e.2) (placed e.1 e.2)
    (oldSide p (column p e) w) false r
  change Step p.T (dir r (Anchor.pin ..) (anchor p (column p e) w false r)).1
    (dir r (Anchor.pin ..) (anchor p (column p e) w false r)).2 at h
  rw [anchor_pin e w meet false r] at h
  exact h

theorem outlet (c:Col p) (w:Time p) (meet:meets p c w) (r:Fin 4):
    Step p.T (dir r (anchor p c w true r) (trackedPin p c w true r)).1
      (dir r (anchor p c w true r) (trackedPin p c w true r)).2:=by
  obtain ⟨e,rfl⟩:=(events p).surjective c
  have h:=Anchor.attached p.T (column p e) (lo p e.1 e.2) (room e.1 e.2) (placed e.1 e.2)
    (oldSide p (column p e) w) true r
  change Step p.T (dir r (anchor p (column p e) w true r) (Anchor.pin ..)).1
    (dir r (anchor p (column p e) w true r) (Anchor.pin ..)).2 at h
  rw [anchor_pin e w meet true r] at h
  exact h

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.inlet
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.outlet
