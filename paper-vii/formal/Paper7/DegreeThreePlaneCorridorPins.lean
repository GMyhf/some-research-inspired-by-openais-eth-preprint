import Paper7.DegreeThreePlaneCorridorMeetings
import Paper7.DegreeThreePlaneCorridorPaths

/-! Every computed height is a genuine row of the finite board.  Across
an interval with no meeting, the actual seam pins are joined by the
directed straight-column walk, including the final straight column. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross Mesh Realization
open scoped Classical
variable {p:PlaneCross.Address.Input}

theorem action_bounds {q:ℕ} (c:Board.Column q) {x:ℤ} (h:0≤x ∧ x<(q:ℤ)):
    0≤action c x ∧ action c x<(q:ℤ):=by
  cases c with
  | straight=>exact h
  | swap lo room=>
    change 0≤swapRow lo x ∧ swapRow lo x<(q:ℤ)
    unfold swapRow;split_ifs <;>omega

theorem fold_bounds {q:ℕ} (cs:List (Board.Column q)) {x:ℤ} (h:0≤x ∧ x<(q:ℤ)):
    0≤cs.foldl (fun x c=>action c x) x ∧ cs.foldl (fun x c=>action c x) x<(q:ℤ):=by
  induction cs generalizing x with
  | nil=>exact h
  | cons c cs ih=>exact ih (action_bounds c h)

theorem wire_bounds (cut:ℕ) (w:Time p):0≤wireHeight p cut w ∧ wireHeight p cut w<(3*p.m:ℕ):=by
  unfold wireHeight height
  apply fold_bounds
  rw [wire_rank]
  have h:=w.isLt
  unfold Compiler.count;omega

def wireRow (p:PlaneCross.Address.Input) (cut:ℕ) (w:Time p):Time p:=
  ⟨(wireHeight p cut w).toNat,by have h:=wire_bounds cut w;omega⟩

theorem wireRow_val (cut:ℕ) (w:Time p):((wireRow p cut w).val:ℤ)=wireHeight p cut w:=
  Int.toNat_of_nonneg (wire_bounds cut w).1

theorem row_initial (w:Time p):wireRow p 0 w=w.rev:=by
  apply Fin.ext
  have h:((wireRow p 0 w).val:ℤ)=(w.rev.val:ℤ):=by rw [wireRow_val,wire_initial]
  exact_mod_cast h

theorem row_final (w:Time p):wireRow p (K p.T+1) w=dest p.T w:=by
  apply Fin.ext
  have h:((wireRow p (K p.T+1) w).val:ℤ)=((dest p.T w).val:ℤ):=by
    rw [wireRow_val,wireHeight,height_terminal,height_final,wire_dest]
  exact_mod_cast h

theorem quiet_step_ext (c:Fin (K p.T+1)) (w:Time p)
    (none:∀h:c.val<K p.T,¬meets p ⟨c.val,h⟩ w):wireHeight p (c.val+1) w=wireHeight p c.val w:=by
  by_cases real:c.val<K p.T
  · exact quiet_step ⟨c.val,real⟩ w (none real)
  · have eq_:c.val=K p.T:=by have:=c.isLt;omega
    rw [eq_];exact height_terminal _

theorem quiet_interval (a b:ℕ) (ord:a≤b) (cap:b≤K p.T+1) (w:Time p)
    (none:∀c:Col p,a≤c.val→c.val<b→¬meets p c w):wireHeight p b w=wireHeight p a w:=by
  induction b,ord using Nat.le_induction with
  | base=>rfl
  | succ b ab ih=>
    have edge:=quiet_step_ext (p:=p) ⟨b,cap⟩ w (fun h=>none ⟨b,h⟩ ab (Nat.lt_succ_self b))
    exact edge.trans (ih (Nat.le_of_succ_le cap) (fun c low high=>none c low (by omega)))

theorem row_quiet (a b:ℕ) (ord:a≤b) (cap:b≤K p.T+1) (w:Time p)
    (none:∀c:Col p,a≤c.val→c.val<b→¬meets p c w):wireRow p b w=wireRow p a w:=by
  apply Fin.ext
  exact congrArg Int.toNat (quiet_interval a b ord cap w none)

theorem free_column (c:Fin (K p.T+1)) (w:Time p)
    (none:∀h:c.val<K p.T,¬meets p ⟨c.val,h⟩ w):disjointRow p.T c (wireRow p c.val w):=by
  unfold disjointRow
  split_ifs with real
  · let c':Col p:=⟨c.val,real⟩
    obtain ⟨e,eq_⟩:=(events p).surjective c'
    have val_:(column p e).val=c.val:=congrArg Fin.val eq_
    have miss:¬meets p (column p e) w:=by rw [show column p e=c' from eq_];exact none real
    have h:=height_other e w miss
    have placed_:=placed e.1 e.2
    change (Board.source p.T).get (column p e)=_ at placed_
    rw [show column p e=c' from eq_] at placed_
    change (Board.source p.T)[c.val]'real=_ at placed_
    rw [placed_]
    rw [val_,←wireRow_val] at h
    rcases h with low|high
    · exact Or.inl (by exact_mod_cast low)
    · exact Or.inr (by exact_mod_cast high)

theorem wire_span (a b:Fin (K p.T+2)) (ord:a.val≤b.val) (w:Time p) (r:Fin 4)
    (none:∀c:Col p,a.val≤c.val→c.val<b.val→¬meets p c w):
    Along p.T r (.pin a (wireRow p a.val w) r) (.pin b (wireRow p b.val w) r):=by
  have cap:b.val≤K p.T+1:=by have:=b.isLt;omega
  rw [row_quiet a.val b.val ord cap w none]
  apply pin_span a b ord
  intro c low high
  have same:=row_quiet a.val c.val low (by have:=c.isLt;omega) w
    (fun d begin within=>none d begin (within.trans high))
  rw [←same]
  exact free_column c w (fun h=>none ⟨c.val,h⟩ low high)

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.wire_span
