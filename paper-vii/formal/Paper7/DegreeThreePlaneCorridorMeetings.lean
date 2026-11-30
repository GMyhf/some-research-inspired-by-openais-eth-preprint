import Paper7.DegreeThreePlaneCorridorHeights

/-! At each actual column precisely the two scheduled occurrences lie in
the exchanged rows. All other occurrences pass through a straight lane. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross Mesh Realization
open scoped Classical
variable {p:PlaneCross.Address.Input}

theorem phase_fresh (t:PlaneCross.Address.A p) (z:ℕ):
    phaseRow p t z (PlaneCross.Address.order p t)=(Compiler.count p:ℤ)-1-t.val+z:=by
  simp [phaseRow]

theorem phase_old (t:PlaneCross.Address.A p) (z:Cross p t):
    phaseRow p t z.val (PlaneCross.Address.idAt p t.val (PlaneCross.Address.typedCrossings p t)[z.val])=
      (Compiler.count p:ℤ)-1-t.val+z.val+1:=by
  obtain ⟨old,_,index⟩:=crossing_rank t z
  unfold phaseRow
  rw [if_pos old,index,if_neg (Nat.lt_irrefl _)]
  omega

theorem phase_other (t:PlaneCross.Address.A p) (z:Cross p t) (a:PlaneCross.Address.A p)
    (fresh:a≠PlaneCross.Address.order p t)
    (old:a≠PlaneCross.Address.idAt p t.val (PlaneCross.Address.typedCrossings p t)[z.val]):
    phaseRow p t z.val a<(Compiler.count p:ℤ)-1-t.val+z.val ∨
      (Compiler.count p:ℤ)-1-t.val+z.val+2≤phaseRow p t z.val a:=by
  obtain ⟨prior,_,index⟩:=crossing_rank t z
  by_cases earlier:(PlaneCross.Address.rank p a).val<t.val
  · have neq:below p t.val a≠z.val:=by
      intro eq_
      exact old (below_inj t.val earlier prior (eq_.trans index.symm))
    unfold phaseRow;rw [if_pos earlier]
    split_ifs <;>omega
  · have neq:(PlaneCross.Address.rank p a).val≠t.val:=by
      intro eq_
      apply fresh
      apply PlaneCross.Address.rank_inj p
      rw [PlaneCross.Address.rank_order];exact Fin.ext eq_
    unfold phaseRow;rw [if_neg earlier,if_neg neq]
    omega

def wireAddress (p:PlaneCross.Address.Input) (w:Time p):PlaneCross.Address.A p:=
  PlaneCross.Address.order p (w.cast (Nat.mul_comm ..))

theorem wire_rank (w:Time p):(PlaneCross.Address.rank p (wireAddress p w)).val=w.val:=by
  simp [wireAddress]

theorem wire_new (e:Event p):wireAddress p (newWire p e)=PlaneCross.Address.order p e.1:=by
  unfold wireAddress newWire clock
  congr 1

theorem wire_old (e:Event p):wireAddress p (oldWire p e)=
    PlaneCross.Address.idAt p e.1.val (PlaneCross.Address.typedCrossings p e.1)[e.2.val]:=by
  unfold wireAddress oldWire oldTime clock
  exact PlaneCross.Address.order_rank ..

theorem wire_injective:Function.Injective (wireAddress p):=by
  intro a b h
  apply Fin.ext
  have eq_:=congrArg (fun j:PlaneCross.Address.A p=>(PlaneCross.Address.rank p j).val) h
  simpa only [wire_rank] using eq_

theorem wire_dest (w:Time p):(wireAddress p w).val=(dest p.T w).val:=by
  let t:PlaneCross.Address.A p:=w.cast (Nat.mul_comm ..)
  have e:=label_clock p t
  change (PlaneCross.Address.order p t).val=Occurrence.address (OuterSkeleton.label p.T w)
  rw [←Occurrence.item_address p.T (PlaneCross.Address.order p t)]
  have same:clock p t=w:=by apply Fin.ext;rfl
  rw [←same,e]

def wireHeight (p:PlaneCross.Address.Input) (cut:ℕ) (w:Time p):ℤ:=height p cut (wireAddress p w)

theorem wire_initial (w:Time p):wireHeight p 0 w=(w.rev.val:ℤ):=by
  rw [wireHeight,height_zero,wire_rank]
  have h:=w.isLt
  rw [Fin.val_rev]
  unfold Compiler.count;omega

theorem wire_final (w:Time p):wireHeight p (K p.T) w=((dest p.T w).val:ℤ):=by
  rw [wireHeight,height_final,wire_dest]

theorem height_new (e:Event p):wireHeight p (column p e).val (newWire p e)=(lo p e.1 e.2:ℤ):=by
  rw [wireHeight,wire_new,height_at,phase_fresh,lo_cast]

theorem height_old (e:Event p):wireHeight p (column p e).val (oldWire p e)=(lo p e.1 e.2:ℤ)+1:=by
  rw [wireHeight,wire_old,height_at,phase_old,lo_cast]

theorem height_other (e:Event p) (w:Time p) (miss:¬meets p (column p e) w):
    wireHeight p (column p e).val w<(lo p e.1 e.2:ℤ) ∨
      (lo p e.1 e.2:ℤ)+2≤wireHeight p (column p e).val w:=by
  have h:¬(newWire p e=w ∨ oldWire p e=w):=by simpa only [meets_column] using miss
  rw [wireHeight,height_at,lo_cast]
  apply phase_other
  · intro eq_;apply h;left
    apply wire_injective
    exact (wire_new e).trans eq_.symm
  · intro eq_;apply h;right
    apply wire_injective
    exact (wire_old e).trans eq_.symm

theorem quiet_step (c:Col p) (w:Time p) (miss:¬meets p c w):wireHeight p (c.val+1) w=wireHeight p c.val w:=by
  obtain ⟨e,rfl⟩:=(events p).surjective c
  have h:=height_other e w miss
  unfold wireHeight
  rw [height_step]
  change action (Board.source p.T)[((frame p e.1).columns e.2).val] (height p (column p e).val (wireAddress p w))=_
  rw [placed]
  change swapRow (lo p e.1 e.2) (height p (column p e).val (wireAddress p w))=
    height p (column p e).val (wireAddress p w)
  unfold swapRow
  change wireHeight p (column p e).val w<(lo p e.1 e.2:ℤ) ∨
    (lo p e.1 e.2:ℤ)+2≤wireHeight p (column p e).val w at h
  split_ifs <;>simp_all [wireHeight]

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.height_other
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.quiet_step
