import Paper7.FinitePrecisionPathPrices
import Paper7.FinitePrecisionRadius
/-! Every quotient in this receiver is legal on the independent word box.
Correctness is tested only at the two actual menus. An attained path must
cross the locality radius at those two points. -/
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision
variable {ι:Type} [Fintype ι] [DecidableEq ι] {side:ι→ℕ}

theorem full_box {p w b:ℕ} {paths:List (List ℕ)} {f:Box side→Word w}
    (c:ProfileGate side paths w f) (x y:Box side) (equal_:Agree b x y)
    (pfit:p≤w) (separate:narrow pfit (f x)≠narrow pfit (f y)):
    ∃s∈paths,b<depthOfSchedule s+p:=by
  obtain ⟨s,mem,h⟩:=maximal_weight_path c
  have stable:=local_low_stable (pathGate_local h) pfit
  exact ⟨s,mem,lt_of_not_ge (fun bad=>separate (stable x y (agree_mono bad equal_)))⟩

theorem cap_occurs (s:List ℕ) (non:s≠[]):capPeak s∈s:=by
  induction s with
  | nil=>contradiction
  | cons a rest ih=>
    by_cases h:rest=[]
    · subst rest;simp [capPeak]
    · rcases le_total a (capPeak rest) with ha|ha
      · rw [capPeak,max_eq_right ha];exact List.mem_cons_of_mem _ (ih h)
      · rw [capPeak,max_eq_left ha];exact List.mem_cons_self

theorem full_box_peak {w b d:ℕ} {paths:List (List ℕ)} {f:Box side→Word w}
    (c:ProfileGate side paths w f) (x y:Box side) (equal_:Agree b x y)
    (one:1≤w) (separate:narrow one (f x)≠narrow one (f y))
    (bpos:0<b) (depth:0<d) (limit:∀s∈paths,s.length≤d):
    ∃s∈paths,b≤depthOfSchedule s ∧ ∃a∈s,2^(b/d+(if b%d=0 then 0 else 1))-1≤a:=by
  obtain ⟨s,mem,large⟩:=full_box c x y equal_ one separate
  have need:b≤depthOfSchedule s:=by omega
  have non:s≠[]:=by rintro rfl;change b≤0 at need;omega
  have eq_:d*(b/d)+b%d=b:=by simpa [Nat.add_comm] using Nat.mod_add_div b d
  have lb:optimalPeak (b/d) (b%d)≤capPeak s:=(lower_balanced_caps depth (Nat.mod_lt _ depth) s (limit s mem) (eq_.le.trans need)).2
  exact ⟨s,mem,need,capPeak s,cap_occurs s non,lb⟩

end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.full_box_peak
