import Paper7.MainLayoutGeometry

/-! Occupied-cell assignment for arbitrary finite label data. Every occurrence
gets a different copy within its joint-label fiber. All surplus cells are
empty. Variables may occur many times; empty factor scopes require no cell. -/

namespace Paper7.MainLayout
open scoped BigOperators

variable {T A V I F : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
variable [Fintype I]
variable (v:I→V) (f:I→F) (a:V→T→A) (d:F→T→A)

def joint (i:I) : Label T A := fun t => (a (v i) t,d (f i) t)

abbrev Fiber (u:Label T A) := {i:I // joint v f a d i=u}

noncomputable def multiplicity (u:Label T A) := Fintype.card (Fiber v f a d u)

noncomputable def copies := Finset.univ.sup (multiplicity v f a d)

theorem multiplicity_le_copies (u:Label T A) : multiplicity v f a d u≤copies v f a d :=
  Finset.le_sup (f := multiplicity v f a d) (Finset.mem_univ u)

noncomputable def address (h:ℕ) (enough:∀u,multiplicity v f a d u≤h) (i:I) :
    Fin h × Label T A :=
  ((Fintype.equivFin (Fiber v f a d (joint v f a d i)) ⟨i,rfl⟩).castLE (enough _),joint v f a d i)

noncomputable def cell {h:ℕ} (c:Fin h) (u:Label T A) : Option V :=
  if hc:c.val<multiplicity v f a d u then some (v ((Fintype.equivFin (Fiber v f a d u)).symm ⟨c.val,hc⟩).val)
  else none

omit [DecidableEq T] [Fintype A] in
theorem cell_address (h:ℕ) (enough:∀u,multiplicity v f a d u≤h) (i:I) :
    cell v f a d (address v f a d h enough i).1 (address v f a d h enough i).2=some (v i) := by
  let e := Fintype.equivFin (Fiber v f a d (joint v f a d i))
  let j := e ⟨i,rfl⟩
  have bound : j.val<multiplicity v f a d (joint v f a d i) := j.isLt
  change (if hc:j.val<multiplicity v f a d (joint v f a d i) then
    some (v (e.symm ⟨j.val,hc⟩).val) else none) = _
  rw [dif_pos bound]
  change some (v (e.symm (e ⟨i,rfl⟩)).val)=_
  rw [e.symm_apply_apply]

omit [DecidableEq T] [Fintype A] in
theorem cell_coherent {h:ℕ} (c:Fin h) (u:Label T A) (w:V) (hit:cell v f a d c u=some w)
    (t:T) : (u t).1=a w t := by
  unfold cell at hit
  split at hit
  next hc =>
    let pos := (Fintype.equivFin (Fiber v f a d u)).symm ⟨c.val,hc⟩
    have ej := congrFun pos.property t
    have ev : v pos.val=w := Option.some.inj hit
    simpa [joint,← ev] using (congrArg Prod.fst ej).symm
  next => simp at hit

noncomputable def fromLabels (h:ℕ) (enough:∀u,multiplicity v f a d u≤h) :
    Packing T A V I F (Fin h) v f where
  cells := cell v f a d
  place := address v f a d h enough
  source := cell_address v f a d h enough
  varLabel := a
  facLabel := d
  coherent := cell_coherent v f a d
  owns := fun _ _ => rfl

theorem copies_bound (B:ℕ) (each:∀u,multiplicity v f a d u≤B) : copies v f a d≤B :=
  Finset.sup_le (fun u _ => each u)

end Paper7.MainLayout

#print axioms Paper7.MainLayout.cell_address
#print axioms Paper7.MainLayout.fromLabels
