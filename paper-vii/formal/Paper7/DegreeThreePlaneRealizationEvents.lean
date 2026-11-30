import Paper7.DegreeThreePlaneRealizationColumns

/-! Every column of the physical board is a unique chronological event.
Its two participating occurrences are the actual new line and the
corresponding member of the calculated, target-sorted old crossing list. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Mesh OuterSkeleton
open scoped Classical
variable {p:PlaneCross.Address.Input}
abbrev Col (p:PlaneCross.Address.Input):=Fin (K p.T)
abbrev Cross (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p):=Fin (PlaneCross.Address.typedCrossings p t).length
abbrev Event (p:PlaneCross.Address.Input):=Σt:PlaneCross.Address.A p,Cross p t
def column (p:PlaneCross.Address.Input) (e:Event p):Col p:=(frame p e.1).columns e.2
theorem col_before {t u:PlaneCross.Address.A p} (h:t<u) (z:Cross p t) (w:Cross p u):
    column p ⟨t,z⟩<column p ⟨u,w⟩:=by
  exact (col_lt t z).trans_le ((width_mono p h u.isLt.le).trans (col_ge u w))
theorem column_inj (p:PlaneCross.Address.Input):Function.Injective (column p):=by
  rintro ⟨a,i⟩ ⟨b,j⟩ hit
  rcases lt_trichotomy a b with h|eq|h
  · exact ((ne_of_lt (col_before h i j)) hit).elim
  · subst b;exact congrArg (Sigma.mk a) ((frame p a).columns.injective hit)
  · exact ((ne_of_lt (col_before h j i)) hit.symm).elim
theorem before_surj (p:PlaneCross.Address.Input) (t:ℕ) (bound:t≤Compiler.count p) (x:Col p) (in_:x.val<width p t):
    ∃e:Event p,column p e=x:=by
  induction t with
  | zero=>rw [width_zero] at in_;omega
  | succ t ih=>
    let i:PlaneCross.Address.A p:=⟨t,bound⟩
    by_cases old:x.val<width p t
    · exact ih (Nat.le_of_succ_le bound) old
    · let z:Cross p i:=⟨x.val-width p t,by have e:=width_succ i;change width p (t+1)=width p t+(PlaneCross.Address.typedCrossings p i).length at e;omega⟩
      exact ⟨⟨i,z⟩,by apply Fin.ext;change width p t+(x.val-width p t)=x.val;omega⟩
def events (p:PlaneCross.Address.Input):Event p≃Col p:=
  Equiv.ofBijective (column p) ⟨column_inj p,fun c=>before_surj p _ le_rfl c (by rw [width_end];exact c.isLt)⟩
def newWire (p:PlaneCross.Address.Input) (e:Event p):Time p:=clock p e.1
def oldWire (p:PlaneCross.Address.Input) (e:Event p):Time p:=
  oldTime p e.1.val (PlaneCross.Address.typedCrossings p e.1)[e.2.val]
theorem earlier_wire (p:PlaneCross.Address.Input) (e:Event p):oldWire p e < newWire p e:=time_before ..
theorem old_wire_inj (t:PlaneCross.Address.A p):Function.Injective (fun z:Cross p t=>oldWire p ⟨t,z⟩):=by
  intro a b eq
  have same:=old_time_inj p _ eq
  have no:(PlaneCross.Address.typedCrossings p t).Nodup:=Schedule.unique_ ..
  exact List.nodup_iff_injective_getElem.mp no same
def meets (p:PlaneCross.Address.Input) (c:Col p) (w:Time p):Prop:=
  let e:Event p:=(events p).symm c
  newWire p e=w ∨ oldWire p e=w
def oldSide (p:PlaneCross.Address.Input) (c:Col p) (w:Time p):Bool:=decide (oldWire p ((events p).symm c)=w)
@[simp] theorem meets_column (p:PlaneCross.Address.Input) (e:Event p) (w:Time p):meets p (column p e) w ↔ newWire p e=w ∨ oldWire p e=w:=by
  change (newWire p ((events p).symm ((events p) e))=w ∨ oldWire p ((events p).symm ((events p) e))=w) ↔ _
  rw [Equiv.symm_apply_apply]
theorem side_old (p:PlaneCross.Address.Input) (e:Event p):oldSide p (column p e) (oldWire p e)=true:=by
  change decide (oldWire p ((events p).symm ((events p) e))=_)=true;rw [Equiv.symm_apply_apply];simp
theorem side_new (p:PlaneCross.Address.Input) (e:Event p):oldSide p (column p e) (newWire p e)=false:=by
  change decide (oldWire p ((events p).symm ((events p) e))=_)=false
  rw [Equiv.symm_apply_apply];exact decide_eq_false (ne_of_lt (earlier_wire ..))
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.events
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.old_wire_inj

