import Paper7.DegreeThreePlaneRealizationState
import Paper7.DegreeThreePlaneFrame

/-! The switch columns of a phase form the actual contiguous suffix newly
appended to the board prefix. Older half-ladders and switch interiors
are disjoint from the sites introduced by the next scheduled installation. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Mesh OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
def width (p:PlaneCross.Address.Input) (t:ℕ):ℕ:=Schedule.inversionCount PlaneCross.Occurrence.target (PlaneCross.Address.labels p t)
theorem width_zero (p:PlaneCross.Address.Input):width p 0=0:=by simp [width,Schedule.inversionCount]
theorem width_succ (t:PlaneCross.Address.A p):width p (t.val+1)=width p t.val+(PlaneCross.Address.typedCrossings p t).length:=by
  rw [width,PlaneCross.Address.labels_succ,Schedule.inversionCount,Nat.add_comm];rfl
theorem width_end (p:PlaneCross.Address.Input):width p (Compiler.count p)=K p.T:=by
  rw [width,PlaneCross.Address.labels_end];symm;exact Board.count .. 
theorem width_mono (p:PlaneCross.Address.Input) {u v:ℕ} (lt:u≤v) (bound:v≤Compiler.count p):width p u≤width p v:=by
  induction v,lt using Nat.le_induction with
  | base=>exact le_rfl
  | succ v _ ih=>
    have e:=width_succ (p:=p) ⟨v,bound⟩
    exact (ih (Nat.le_of_succ_le bound)).trans (e ▸ Nat.le_add_right _ _)
theorem width_bound (p:PlaneCross.Address.Input) (t:ℕ) (room:t≤Compiler.count p):width p t≤K p.T:=
  (width_mono p room le_rfl).trans_eq (width_end p)
def frame (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p):Frame p.T (PlaneCross.Address.typedCrossings p t).length where
  occ:=clock p t
  columns:=⟨fun j=>⟨width p t.val+j.val,by
    have a:=j.isLt;have b:=width_succ t;have c:=width_bound p (t.val+1) t.isLt
    omega⟩,fun a b eq=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
theorem col_ge (t:PlaneCross.Address.A p) (j:Fin (PlaneCross.Address.typedCrossings p t).length):width p t.val≤((frame p t).columns j).val:=Nat.le_add_right .. 
theorem col_lt (t:PlaneCross.Address.A p) (j:Fin (PlaneCross.Address.typedCrossings p t).length):((frame p t).columns j).val<width p (t.val+1):=by
  change width p t.val+j.val<_;rw [width_succ];exact Nat.add_lt_add_left j.isLt _
theorem separated {ps:List (Gate p)} {s:Growing.State (setup p) ps} {ids tail} (t:PlaneCross.Address.A p)
    (S:State p t.val (width p t.val) s ids tail) (v:s.net.V) (x:Fresh (PlaneCross.Address.typedCrossings p t).length):
    S.pos v≠(frame p t).place x:=by
  intro eq
  have h:=S.drawn v;rw [eq] at h
  rcases x with ⟨b,r⟩|⟨j,role⟩
  · exact (lt_irrefl t.val) h
  · exact (Nat.not_lt_of_ge (col_ge t j)) h
theorem new_visible (t:PlaneCross.Address.A p) (x:Fresh (PlaneCross.Address.typedCrossings p t).length):
    visible (t.val+1) (width p (t.val+1)) ((frame p t).place x):=by
  rcases x with ⟨b,r⟩|⟨j,role⟩
  · exact Nat.lt_succ_self t.val
  · exact col_lt t j
theorem visible_mono {p:PlaneCross.Address.Input} {u v k l:ℕ} (time:u≤v) (col:k≤l) {x:Bank p} (within:visible u k x):visible v l x:=by
  cases x with
  | base=>trivial
  | half=>exact Nat.lt_of_lt_of_le within time
  | inside=>exact Nat.lt_of_lt_of_le within col
  | pin=>exact within
def vertex (t:PlaneCross.Address.A p) (S:State p t.val (width p t.val) (PlaneCross.Address.state p (PlaneCross.Address.labels p t.val)) (births p t.val) tail):
    (Growing.add (PlaneCross.Address.state p (PlaneCross.Address.labels p t.val)) (PlaneCross.Occurrence.item p.T (PlaneCross.Address.order p t))
      (PlaneCross.Address.typedCrossings p t)).net.V↪Bank p:=
  ⟨(frame p t).vertex _ (PlaneCross.Address.presented p _) _ _ S.pos,
    (frame p t).vertex_injective _ _ _ _ S.pos S.pos.injective (separated t S)⟩
theorem vertex_visible {tail} (t:PlaneCross.Address.A p) (S:State p t.val (width p t.val)
    (PlaneCross.Address.state p (PlaneCross.Address.labels p t.val)) (births p t.val) tail) (v:_):
    visible (t.val+1) (width p (t.val+1)) (vertex t S v):=by
  rcases (frame p t).vertex_image _ (PlaneCross.Address.presented p _) _ _ S.pos v with ⟨u,h⟩|⟨x,h⟩
  · change visible _ _ ((frame p t).vertex _ _ _ _ S.pos v);rw [h]
    apply visible_mono (Nat.le_succ _) _ (S.drawn u);rw [width_succ];omega
  · change visible _ _ ((frame p t).vertex _ _ _ _ S.pos v);rw [h];exact new_visible t x
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.vertex_visible

