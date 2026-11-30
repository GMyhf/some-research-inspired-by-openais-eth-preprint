import Paper7.DegreeThreePlaneCorridorAnchors

/-! Unconditional directed corridors for the actual printed board: from
the original left half-ladder to the first meeting, between consecutive
meetings, and to the final right half-ladder.  The zero-meeting case uses
the same finite-column traversal. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross Mesh Realization
open scoped Classical
variable {p:PlaneCross.Address.Input}

theorem first_corridor (c:Col p) (w:Time p) (r:Fin 4) (meet:meets p c w)
    (none:∀d:Col p,d.val<c.val→¬meets p d w):
    arrives r (.half false w r) (anchor p c w false r):=by
  apply joined r (u:=.pin 0 (wireRow p 0 w) r) (v:=trackedPin p c w false r)
  · rw [row_initial];exact Step.leftRail w r
  · trivial
  · apply wire_span 0 (cut p c false) (by simp [cut]) w r
    intro d _ high;exact none d (by simpa only [cut,Bool.false_eq_true,if_false,Nat.add_zero] using high)
  · trivial
  · exact inlet c w meet r

theorem middle_corridor (a b:Col p) (ord:a<b) (w:Time p) (r:Fin 4)
    (left:meets p a w) (right:meets p b w)
    (none:∀d:Col p,a<d→d<b→¬meets p d w):
    arrives r (anchor p a w true r) (anchor p b w false r):=by
  apply joined r (u:=trackedPin p a w true r) (v:=trackedPin p b w false r)
  · exact outlet a w left r
  · trivial
  · apply wire_span (cut p a true) (cut p b false) (by
      change a.val+1≤b.val+0;exact Nat.succ_le_of_lt ord) w r
    intro d low high
    apply none d
    · change a.val<d.val;change a.val+1≤d.val at low;omega
    · change d.val<b.val;simpa only [cut,Bool.false_eq_true,if_false,Nat.add_zero] using high
  · trivial
  · exact inlet b w right r

theorem last_corridor (a:Col p) (w:Time p) (r:Fin 4) (meet:meets p a w)
    (none:∀d:Col p,a<d→¬meets p d w):
    arrives r (anchor p a w true r) (.half true w r):=by
  apply joined r (u:=trackedPin p a w true r)
    (v:=.pin (Fin.last (K p.T+1)) (wireRow p (K p.T+1) w) r)
  · exact outlet a w meet r
  · trivial
  · apply wire_span (cut p a true) (Fin.last (K p.T+1)) (by
      change a.val+1≤K p.T+1;have:=a.isLt;omega) w r
    intro d low _
    apply none d;change a.val<d.val;change a.val+1≤d.val at low;omega
  · trivial
  · rw [row_final];exact Step.rightRail w r

theorem no_corridor_meetings (w:Time p) (r:Fin 4) (none:∀d:Col p,¬meets p d w):
    arrives r (.half false w r) (.half true w r):=by
  apply joined r (u:=.pin 0 (wireRow p 0 w) r)
    (v:=.pin (Fin.last (K p.T+1)) (wireRow p (K p.T+1) w) r)
  · rw [row_initial];exact Step.leftRail w r
  · trivial
  · exact wire_span 0 (Fin.last (K p.T+1)) (Nat.zero_le _) w r (fun d _ _=>none d)
  · trivial
  · rw [row_final];exact Step.rightRail w r

theorem at_event (c:Col p) (w:Time p) (r:Fin 4) (meet:meets p c w):
    arrives r (tail p c.val w r) (anchor p c w false r):=by
  by_cases seen:(history p c.val w).Nonempty
  · obtain ⟨early,hit,gap,at_tail⟩:=last_gap seen
    rw [at_tail r]
    exact middle_corridor _ c early w r hit meet gap
  · obtain ⟨gap,at_tail⟩:=first_gap seen
    rw [at_tail r]
    exact first_corridor c w r meet gap

theorem at_end (w:Time p) (r:Fin 4):arrives r (tail p (K p.T) w r) (.half true w r):=by
  by_cases seen:(history p (K p.T) w).Nonempty
  · obtain ⟨_,hit,gap,at_tail⟩:=last_gap seen
    rw [at_tail r]
    exact last_corridor _ w r hit (fun d lt=>gap d lt d.isLt)
  · obtain ⟨gap,at_tail⟩:=first_gap seen
    rw [at_tail r]
    exact no_corridor_meetings w r (fun d=>gap d d.isLt)

theorem original (p:PlaneCross.Address.Input):Connections p:=⟨at_event,at_end⟩

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.original
