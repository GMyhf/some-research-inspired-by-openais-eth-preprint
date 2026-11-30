import Paper7.DegreeThreePlaneRealizationTail
import Paper7.DegreeThreePlaneRealizationPlaced
import Paper7.DegreeThreePlaneFaces

/-! The global corridor theorem is used only between successive meetings
of one named line. This derives the exact per-phase before/after anchors
and the unchanged tails of every line which misses that phase. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
structure Connections (p:PlaneCross.Address.Input):Prop where
  at_event:∀(c:Col p) (w:Time p) (r:Fin 4),meets p c w→arrives r (tail p c.val w r) (anchor p c w false r)
  at_end:∀(w:Time p) (r:Fin 4),arrives r (tail p (K p.T) w r) (.half true w r)
theorem frame_placed (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p):(frame p t).Placed:=fun z=>⟨lo p t z,room t z,placed t z⟩
theorem meets_old_iff (t:PlaneCross.Address.A p) (z:Cross p t) (j:Fin (PlaneCross.Address.labels p t.val).length):
    meets p (column p ⟨t,z⟩) (oldTime p t.val j) ↔ (PlaneCross.Address.typedCrossings p t)[z.val]=j:=by
  rw [meets_column]
  have ne:newWire p ⟨t,z⟩≠oldTime p t.val j:=by
    intro eq;have same:=congrArg (Fin.val : Time p→ℕ) eq
    have lt:=time_before p t.val j;change t.val=(oldTime p t.val j).val at same;omega
  simp only [ne,false_or,oldWire,(old_time_inj p t.val).eq_iff]
theorem prior_tail (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4):
    tail p (column p ⟨t,z⟩).val (oldWire p ⟨t,z⟩) r=tail p (width p t.val) (oldWire p ⟨t,z⟩) r:=by
  apply tail_quiet (col_ge t z)
  intro d low high hit
  obtain ⟨v,rfl⟩:=phase_of t d low (high.trans (col_lt t z))
  have equal_:=((meets_old_iff t v _).mp hit)
  have same:oldWire p ⟨t,v⟩=oldWire p ⟨t,z⟩:=congrArg (oldTime p t.val) equal_
  exact (ne_of_lt high) (congrArg (fun u:Cross p t=>(column p ⟨t,u⟩).val) (old_wire_inj t same))
theorem hit_tail (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4):
    tail p (width p (t.val+1)) (oldWire p ⟨t,z⟩) r=anchor p (column p ⟨t,z⟩) (oldWire p ⟨t,z⟩) true r:=by
  apply tail_update _ ((meets_column ..).mpr (.inr rfl)) (col_lt t z)
  intro d low high hit
  obtain ⟨v,rfl⟩:=phase_of t d ((col_ge t z).trans (le_of_lt low)) high
  have equal_:=((meets_old_iff t v _).mp hit)
  have same:oldWire p ⟨t,v⟩=oldWire p ⟨t,z⟩:=congrArg (oldTime p t.val) equal_
  exact (ne_of_lt low) (congrArg (fun u:Cross p t=>column p ⟨t,u⟩) (old_wire_inj t same).symm)
theorem miss_tail (t:PlaneCross.Address.A p) (j:Fin (PlaneCross.Address.labels p t.val).length)
    (miss:j∉PlaneCross.Address.typedCrossings p t) (r:Fin 4):
    tail p (width p (t.val+1)) (oldTime p t.val j) r=tail p (width p t.val) (oldTime p t.val j) r:=by
  apply tail_quiet (by rw [width_succ];omega)
  intro d low high hit;obtain ⟨z,rfl⟩:=phase_of t d low high
  have e:=(meets_old_iff t z j).mp hit
  exact miss (e ▸ List.getElem_mem ..)
theorem own_before (t:PlaneCross.Address.A p) (z:Fin ((PlaneCross.Address.typedCrossings p t).length+1)) (r:Fin 4):
    tail p (width p t.val+z.val) (clock p t) r=(frame p t).before z r:=by
  refine Fin.cases ?_ (fun k=>?_) z
  · simp only [Fin.val_zero,Nat.add_zero,initial_tail,Frame.before];rfl
  · have h:=tail_step (p:=p) (c:=column p ⟨t,k⟩) (w:=clock p t) ((meets_column ..).mpr (.inl rfl)) r
    change tail p (width p t.val+k.val+1) (clock p t) r=_ at h
    change tail p (width p t.val+(k.val+1)) (clock p t) r=_
    rw [←Nat.add_assoc,h]
    simp only [Frame.before,Fin.val_succ,Nat.succ_ne_zero,Nat.add_sub_cancel,anchor,
      show oldSide p (column p ⟨t,k⟩) (clock p t)=false from side_new p ⟨t,k⟩];rfl
theorem fresh_tail (t:PlaneCross.Address.A p) (r:Fin 4):tail p (width p (t.val+1)) (clock p t) r=
    (frame p t).before (Fin.last _) r:=by rw [width_succ];exact own_before t (Fin.last _) r
theorem new_arrives (h:Connections p) (t:PlaneCross.Address.A p) (z:Fin ((PlaneCross.Address.typedCrossings p t).length+1))
    (room:z.val<(PlaneCross.Address.typedCrossings p t).length) (r:Fin 4):
    arrives r ((frame p t).before z r) ((frame p t).after_ z r):=by
  let j:Cross p t:=⟨z.val,room⟩
  have f:=h.at_event (column p ⟨t,j⟩) (clock p t) r ((meets_column ..).mpr (.inl rfl))
  change arrives r (tail p (width p t.val+z.val) (clock p t) r) _ at f
  rw [own_before t z r] at f
  have eq_:anchor p (column p ⟨t,j⟩) (clock p t) false r=(frame p t).after_ z r:=by
    simp only [anchor,show oldSide p (column p ⟨t,j⟩) (clock p t)=false from side_new p ⟨t,j⟩,Frame.after_,dif_neg (ne_of_lt room)]
    rfl
  rw [←eq_];exact f

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.fresh_tail

