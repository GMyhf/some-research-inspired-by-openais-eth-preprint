import Paper7.DegreeThreePlaneCorridorRows
import Paper7.DegreeThreePlaneRealizationPlaced
import Paper7.DegreeThreePlaneRealizationEvents

/-! Read the actual board from left to right and update a wire's integer
row at every printed adjacent swap.  The closed phase formula is proved
against this physical column traversal, including zero-length phases. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross Mesh Realization
open scoped Classical
variable {p:PlaneCross.Address.Input}

def action {q:ℕ} (c:Board.Column q) (x:ℤ):ℤ:=match c with
  | .straight=>x
  | .swap lo _=>swapRow lo x

def height (p:PlaneCross.Address.Input) (cut:ℕ) (a:PlaneCross.Address.A p):ℤ:=
  ((Board.source p.T).take cut).foldl (fun x c=>action c x)
    ((Compiler.count p:ℤ)-1-(PlaneCross.Address.rank p a).val)

theorem height_zero (a:PlaneCross.Address.A p):height p 0 a=(Compiler.count p:ℤ)-1-(PlaneCross.Address.rank p a).val:=rfl

theorem height_step (c:Col p) (a:PlaneCross.Address.A p):
    height p (c.val+1) a=action (Board.source p.T)[c.val] (height p c.val a):=by
  unfold height
  rw [List.take_succ_eq_append_getElem c.isLt,List.foldl_append]
  rfl

theorem height_terminal (a:PlaneCross.Address.A p):height p (K p.T+1) a=height p (K p.T) a:=by
  unfold height
  rw [List.take_of_length_le (Nat.le_succ (K p.T)),List.take_length]

theorem lo_cast (t:PlaneCross.Address.A p) (z:Cross p t):
    (lo p t z:ℤ)=(Compiler.count p:ℤ)-1-t.val+z.val:=by
  have tb:t.val<3*p.m:=(clock p t).isLt
  unfold lo Compiler.count
  omega

theorem height_phase (t:PlaneCross.Address.A p) (a:PlaneCross.Address.A p)
    (at_start:height p (width p t.val) a=startRow p t.val a)
    (z:ℕ) (bound:z≤(PlaneCross.Address.typedCrossings p t).length):
    height p (width p t.val+z) a=phaseRow p t z a:=by
  induction z with
  | zero=>simpa only [Nat.add_zero,row_zero] using at_start
  | succ z ih=>
    let j:Cross p t:=⟨z,bound⟩
    have h:=height_step ((frame p t).columns j) a
    rw [placed] at h
    change height p (width p t.val+z+1) a=swapRow (lo p t j) (height p (width p t.val+z) a) at h
    rw [lo_cast,ih (Nat.le_of_succ_le bound)] at h
    simpa only [Nat.add_assoc,phase_step] using h

theorem height_start (t:ℕ) (bound:t≤Compiler.count p) (a:PlaneCross.Address.A p):
    height p (width p t) a=startRow p t a:=by
  induction t with
  | zero=>rw [width_zero,height_zero,start_zero]
  | succ t ih=>
    let u:PlaneCross.Address.A p:=⟨t,bound⟩
    have h:=height_phase u a (ih (Nat.le_of_succ_le bound)) _ le_rfl
    rw [PlaneCross.Address.coord_count,phase_end] at h
    rw [width_succ u]
    rw [←PlaneCross.Address.coord_count] at h
    exact h

theorem height_final (a:PlaneCross.Address.A p):height p (K p.T) a=a.val:=by
  rw [←width_end p,height_start _ le_rfl,start_final]

theorem height_at (t:PlaneCross.Address.A p) (z:Cross p t) (a:PlaneCross.Address.A p):
    height p (column p ⟨t,z⟩).val a=phaseRow p t z.val a:=
  height_phase t a (height_start _ t.isLt.le a) z.val z.isLt.le

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.height_start
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.height_final
