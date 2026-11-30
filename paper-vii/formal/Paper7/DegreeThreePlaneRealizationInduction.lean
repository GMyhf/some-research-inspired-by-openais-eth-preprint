import Paper7.DegreeThreePlaneRealizationResolved
import Paper7.DegreeThreePlaneRealizationPaths
import Paper7.DegreeThreePlaneOpenEnds

/-! The whole chronological sequence of actual named graphs is embedded
at once. After the last phase, every original clause, variable signal
and rail tail is closed at the permanent endpoint in the same drawing. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Numeric OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
def stage (ways:Connections p) (t:PlaneCross.Address.A p) (S:At p t.val):
    State p (t.val+1) (width p (t.val+1)) (nextState t) (clock p t::births p t.val) (tail p (width p (t.val+1))) where
  pos:=vertex t S
  drawn:=vertex_visible t S
  length_:=by simp only [List.length_cons,birth_len]
  variable_ v:=by
    let a:=OuterSkeleton.owner p.T (clock p t)
    have left_:varEdge p v=(setup p).signal (item t).val.1 ↔ a=v:=by
      rw [←currentA];change (setup p).signal (.inl v)=(setup p).signal (.inl a) ↔ a=v
      rw [(setup p).signal.injective.eq_iff,Sum.inl.injEq,eq_comm]
    have right_:varEdge p v≠(setup p).signal (item t).val.2:=by
      rw [clock_right];exact fun e=>Sum.noConfusion ((setup p).signal.injective e)
    change output (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos ((nextState t).ports (varEdge p v))=_
    have update:=Outer.left_step p.T (clock p t) v
    change Outer.left p.T (t.val+1) v=(if a=v then .half false (clock p t) 0 else Outer.left p.T t.val v) at update
    rw [port_ends _ _ _ _ _ _ (nodup t),if_neg right_,was_var S v,update]
    by_cases h:a=v
    · rw [if_pos (left_.mpr h),if_pos h];rfl
    · rw [if_neg (fun e=>h (left_.mp e)),if_neg h]
  clause_ w:=by
    have left_:clsEdge p w≠(setup p).signal (item t).val.1:=by
      rw [clock_left];exact fun e=>Sum.noConfusion ((setup p).signal.injective e)
    have right_:clsEdge p w=(setup p).signal (item t).val.2 ↔ w=clock p t:=by
      rw [←currentB];exact (setup p).signal.injective.eq_iff.trans (clause_inj p).eq_iff
    change output (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos ((nextState t).ports (clsEdge p w))=_
    rw [port_ends _ _ _ _ _ _ (nodup t),if_neg left_,was_cls S w,clause_update]
    by_cases h:w=clock p t
    · rw [if_pos (right_.mpr h),if_pos h,h];rfl
    · rw [if_neg (fun e=>h (right_.mp e)),if_neg h]
  rail_ j:=by
    refine Fin.cases ?_ (fun j=>?_) j
    · intro _ r
      change output (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos
        ((nextState t).tracks ((0:Fin ((PlaneCross.Address.labels p t.val).length+1)),r))=
        dir r (tail p (width p (t.val+1)) (clock p t) r) (.half true (clock p t) r)
      rw [fresh_ends _ _ _ _ _ _ (nodup t),fresh_tail];rfl
    · intro hj r
      have cap:j.val < (births p t.val).length:=by rw [birth_len];exact j.isLt
      change output (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos ((nextState t).tracks (j.succ,r))=
        dir r (tail p (width p (t.val+1)) ((births p t.val)[j.val]'cap) r) (.half true ((births p t.val)[j.val]'cap) r)
      rw [birth_at]
      by_cases hit:j∈meetings t
      · obtain ⟨z,eq⟩:=List.mem_iff_get.mp hit
        subst j
        exact (hit_ends (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos (nodup t) z r).trans
          ((was_cut S z r _).trans (cut_tail t z r))
      · rw [missed_ends _ _ _ _ _ _ (nodup t) j r hit,was_rail S j r,miss_tail t j hit r]
  resolved e v c r:=resolved_actual ways S e v c r

def beginning (p:PlaneCross.Address.Input):At p 0:=by
  unfold At
  have birth:births p 0=[]:=by simp [births,PlaneCross.Address.old]
  rw [width_zero,PlaneCross.Address.labels_nil,birth];exact empty p _
def advance (ways:Connections p) (t:PlaneCross.Address.A p) (S:At p t.val):At p (t.val+1):=by
  unfold At;rw [PlaneCross.Address.labels_succ,births_succ];exact stage ways t S
def run (ways:Connections p) (t:ℕ) (room:t≤Compiler.count p):At p t:=by
  induction t with
  | zero=>exact beginning p
  | succ t ih=>exact advance ways ⟨t,room⟩ (ih (Nat.le_of_succ_le room))
def finished (ways:Connections p) (live:p.T.Live):
    Mesh.Corridor.Wires (Occurrence.crossed p.T).net.G (Step p.T) Site.temporary:=by
  have S:=run ways (Compiler.count p) le_rfl
  unfold At at S
  rw [width_end,PlaneCross.Address.labels_end] at S
  have end_:Compiler.count p=3*p.m:=Nat.mul_comm ..
  rw [end_] at S
  exact S.wires live ways.at_end
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.finished

