import Paper7.AlgebraPermissionPlantedOrder
import Paper7.AlgebraPermissionPathRelabel

/-! Recover the path on the inserted graph from a spanning path through
entry, graph, trailer, and exit. The last core vertex must take the sole
incoming edge of the first trailer vertex. -/
namespace Paper7.PermissionPlantedCut

open CycleCompletion PermissionPlantedOrder PermissionPathRelabel HamiltonianClock
open scoped Classical

variable {X U:Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  (J:X→X→Prop) (s t:X) (h:Spanning U) (y:U)

def edges : Node X U→Node X U→Prop
  | .inl false,v=>v=core s
  | .inl true,_=>False
  | .inr (.inl x),v=>(∃j,v=core j ∧ J x j) ∨ (x=t ∧ v=trail (h.val y))
  | .inr (.inr j),v=>if j=y then v=exit else v=trail (h.val j)

abbrev Outer:=Endpoints (edges J s t h y) entry exit

variable (f:Outer J s t h y)

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem first : f.val.val entry=core s := f.property.2 entry (by simp [entry,exit])

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem inner (x:X) (ne:x≠t) : ∃j:X,f.val.val (core x)=core j ∧ J x j :=
  (f.property.2 (core x) (by simp [core,exit]) : (_ ∨ _)).resolve_right (fun z=>ne z.1)

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem tail_ (j:U) : f.val.val (trail j)=if j=y then exit else trail (h.val j) := by
  have yes:=f.property.2 (trail j) (by simp [trail,exit])
  change (if j=y then _ else _) at yes
  split at yes <;> simp_all

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem bridge : f.val.val (core t)=trail (h.val y) := by
  obtain ⟨v,eq⟩:=f.val.val.surjective (trail (h.val y))
  rcases v with (b|(x|j))
  · cases b
    · rw [first J s t h y f] at eq;simp [core,trail] at eq
    · rw [f.property.1] at eq;simp [trail,entry] at eq
  · have z:=f.property.2 (core x) (by simp [core,exit])
    rcases (z : (_ ∨ _)) with ⟨v,inside,_⟩|⟨rfl,_⟩
    · rw [eq] at inside;simp [core,trail] at inside
    · exact eq
  · rw [tail_ J s t h y f j] at eq
    split at eq
    · contradiction
    · exact (‹j≠y› (h.val.injective (Sum.inr.inj (Sum.inr.inj eq)))).elim

noncomputable def nextCore (x:X):= if ne:x=t then s else (inner J s t h y f x ne).choose

omit [Fintype X] [Fintype U] in
theorem close : nextCore J s t h y f t=s := dif_pos rfl

omit [Fintype X] [Fintype U] in
theorem actual (x:X) (ne:x≠t):f.val.val (core x)=core (nextCore J s t h y f x) ∧ J x (nextCore J s t h y f x):=by
  unfold nextCore;rw [dif_neg ne];exact (inner J s t h y f x ne).choose_spec

omit [Fintype X] [Fintype U] in
theorem misses (x:X) (ne:x≠t):nextCore J s t h y f x≠s:=by
  intro eq
  have same:f.val.val (core x)=f.val.val entry := (actual J s t h y f x ne).1.trans ((congrArg core eq).trans (first J s t h y f).symm)
  have := f.val.val.injective same
  contradiction

omit [Fintype X] [Fintype U] in
theorem injective : Function.Injective (nextCore J s t h y f) := by
  intro x z eq
  by_cases a:x=t <;> by_cases b:z=t
  · exact a.trans b.symm
  · exact (misses J s t h y f z b (eq.symm.trans (a ▸ close J s t h y f))).elim
  · exact (misses J s t h y f x a (eq.trans (b ▸ close J s t h y f))).elim
  · have same: f.val.val (core x)=f.val.val (core z):=(actual J s t h y f x a).1.trans ((congrArg core eq).trans (actual J s t h y f z b).1.symm)
    exact Sum.inl.inj (Sum.inr.inj (f.val.val.injective same))

noncomputable def restricted : Equiv.Perm X := Equiv.ofBijective (nextCore J s t h y f) ((Finite.injective_iff_bijective).mp (injective J s t h y f))

theorem spans : (restricted J s t h y f).IsCycleOn Set.univ := by
  let V:=position f.val.val (core s) f.val.property
  apply HamiltonianClock.spanning _ s (fun x=>V (core x))
  refine ⟨(position_legal f.val.val (core s) f.val.property).1,?_⟩
  intro x ne
  have no:x≠t:=fun eq=>ne (eq ▸ close J s t h y f)
  have real:core ((restricted J s t h y f) x)=f.val.val (core x):=(actual J s t h y f x no).1.symm
  change V (core ((restricted J s t h y f) x))=V (core x)+1
  rw [real]
  apply (position_legal f.val.val (core s) f.val.property).2
  intro eq
  exact ne (Sum.inl.inj (Sum.inr.inj (real.trans eq)))

noncomputable def path : Endpoints J s t :=
  ⟨⟨restricted J s t h y f,spans J s t h y f⟩,close J s t h y f,fun x ne=>(actual J s t h y f x ne).2⟩

#print axioms bridge
#print axioms path
end Paper7.PermissionPlantedCut
