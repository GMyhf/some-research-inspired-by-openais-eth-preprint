import Paper7.DegreeThreePlaneRealizationConnections

/-! One of the two pieces of a split old rail is its new provisional tail.
The other piece terminates at the physical incoming hub and already follows
the intervening corridor. Both directions of the four rails are accounted for. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
def remaining (r:Fin 4):Bool:=decide (r.val%2=1)
def piece (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4) (out:Bool):Bank p×Bank p:=
  let w:=oldWire p ⟨t,z⟩
  let host:=dir r (tail p (width p t.val) w r) (Site.half true w r)
  if out then ((frame p t).d z r 1,host.2) else (host.1,(frame p t).d z r 0)
theorem cut_tail (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4):
    piece t z r (remaining r)=dir r (tail p (width p (t.val+1)) (oldWire p ⟨t,z⟩) r) (.half true (oldWire p ⟨t,z⟩) r):=by
  rw [hit_tail,anchor,side_old]
  fin_cases r <;>rfl
theorem cut_drawn (h:Connections p) (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4) (out:Bool) (clear:out≠remaining r):
    Follow p.T (piece t z r out).1 (piece t z r out).2:=by
  have walk:=h.at_event (column p ⟨t,z⟩) (oldWire p ⟨t,z⟩) r ((meets_column ..).mpr (.inr rfl))
  rw [prior_tail,anchor,side_old] at walk
  cases out <;>fin_cases r <;>first | exact (clear rfl).elim | exact walk
theorem clause_update (t:PlaneCross.Address.A p) (i:Time p):
    clauseStart p (t.val+1) i=if i=clock p t then .half true i 3 else clauseStart p t.val i:=by
  by_cases e:i=clock p t
  · subst i;unfold clauseStart;rw [if_pos (show (clock p t).val<t.val+1 from Nat.lt_succ_self _),if_pos rfl]
  · have ne:i.val≠t.val:=fun h=>e (Fin.ext h)
    unfold clauseStart;by_cases b:i.val<t.val
    · rw [if_pos (by omega),if_pos b,if_neg e]
    · rw [if_neg (by omega),if_neg b,if_neg e]
theorem unborn_clause (t:PlaneCross.Address.A p):clauseStart p t.val (clock p t)=clauseIn p (clock p t):=if_neg (lt_irrefl _)
theorem birth_at (t:ℕ) (j:Fin (PlaneCross.Address.labels p t).length):
    (births p t)[j.val]'(by simpa only [births,PlaneCross.Address.labels,List.length_map] using j.isLt)=oldTime p t j:=by
  change ((PlaneCross.Address.old p t).map _)[j.val]'(by simpa only [PlaneCross.Address.labels,List.length_map] using j.isLt)=_
  exact List.getElem_map _
theorem birth_len (p:PlaneCross.Address.Input) (t:ℕ):(births p t).length=(PlaneCross.Address.labels p t).length:=by
  simp [births,PlaneCross.Address.labels]
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.cut_drawn
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.cut_tail

