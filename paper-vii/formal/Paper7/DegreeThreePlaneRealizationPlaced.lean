import Paper7.DegreeThreePlaneRealizationColumns

/-! Each canonical phase column is the very switch printed by the drawing
board, at its exact lower row. Its proof uses the actual prefix of that board. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Mesh OuterSkeleton
open scoped Classical
variable {p:PlaneCross.Address.Input}
def prefixBoard (p:PlaneCross.Address.Input) (t:ℕ) (room:t≤Compiler.count p):List (Board.Column (3*p.m)):=
  Board.columns _ Occurrence.target (PlaneCross.Address.labels p t) (by
    simp only [PlaneCross.Address.labels,List.length_map,PlaneCross.Address.old_len t room]
    exact room.trans_eq (Nat.mul_comm ..))
theorem board_width (p:PlaneCross.Address.Input) (t:ℕ) (room:t≤Compiler.count p):(prefixBoard p t room).length=width p t:=Board.count .. 
def localBoard (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p):List (Board.Column (3*p.m)):=
  Board.phase Occurrence.target (Occurrence.item p.T (PlaneCross.Address.order p t)) (PlaneCross.Address.labels p t.val) (by
    simp only [PlaneCross.Address.labels,List.length_map,PlaneCross.Address.old_len _ t.isLt.le]
    exact (clock p t).isLt)
theorem board_succ (t:PlaneCross.Address.A p):prefixBoard p (t.val+1) t.isLt=prefixBoard p t.val t.isLt.le++localBoard p t:=by
  unfold prefixBoard
  simp only [PlaneCross.Address.labels_succ,Board.columns];rfl
theorem board_increases (p:PlaneCross.Address.Input) {a b:ℕ} (ord:a≤b) (bound:b≤Compiler.count p):
    prefixBoard p a (ord.trans bound)<+:prefixBoard p b bound:=by
  induction b,ord using Nat.le_induction with
  | base=>rfl
  | succ b _ ih=>
    let t:PlaneCross.Address.A p:=⟨b,bound⟩
    rw [board_succ t]
    exact (ih (Nat.le_of_succ_le bound)).trans (List.prefix_append _ _)
theorem whole_board (p:PlaneCross.Address.Input):prefixBoard p (Compiler.count p) le_rfl=Board.source p.T:=by
  unfold prefixBoard Board.source
  simp only [PlaneCross.Address.labels_end]
theorem board_prefix (p:PlaneCross.Address.Input) (t:ℕ) (room:t≤Compiler.count p):
    prefixBoard p t room<+:Board.source p.T:=by rw [←whole_board];exact board_increases p room le_rfl
def lo (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p) (z:Fin (PlaneCross.Address.typedCrossings p t).length):ℕ:=3*p.m-1-t.val+z.val
theorem room (t:PlaneCross.Address.A p) (z:Fin (PlaneCross.Address.typedCrossings p t).length):lo p t z+2≤3*p.m:=by
  have lt:=z.isLt;have cap:=Schedule.cap Occurrence.target (Occurrence.item p.T (PlaneCross.Address.order p t)) (PlaneCross.Address.labels p t.val)
  have size:(PlaneCross.Address.labels p t.val).length=t.val:=by simp [PlaneCross.Address.labels,PlaneCross.Address.old_len _ t.isLt.le]
  have lt_:(PlaneCross.Address.typedCrossings p t).length≤t.val:=cap.trans_eq size
  have bb:t.val<3*p.m:=(clock p t).isLt
  unfold lo;omega
theorem placed (t:PlaneCross.Address.A p) (z:Fin (PlaneCross.Address.typedCrossings p t).length):
    (Board.source p.T)[((frame p t).columns z).val]=.swap (lo p t z) (room t z):=by
  have wide:(prefixBoard p t.val t.isLt.le).length=width p t.val:=board_width ..
  have locals:(localBoard p t).length=(PlaneCross.Address.typedCrossings p t).length:=List.length_ofFn
  have inside:width p t.val+z.val<(prefixBoard p (t.val+1) t.isLt).length:=by
    rw [board_width,width_succ];exact Nat.add_lt_add_left z.isLt _
  have g:=(board_prefix p (t.val+1) t.isLt).getElem inside
  change (Board.source p.T)[width p t.val+z.val]'_=_
  rw [←g]
  have expanded:=List.getElem_of_eq (board_succ t) inside
  rw [expanded,List.getElem_append_right (by omega)]
  have shift:width p t.val+z.val-(prefixBoard p t.val t.isLt.le).length=z.val:=by omega
  simp only [localBoard,Board.phase,List.getElem_ofFn,shift]
  congr 1
  simp [lo,PlaneCross.Address.labels,PlaneCross.Address.old_len _ t.isLt.le]
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.placed

