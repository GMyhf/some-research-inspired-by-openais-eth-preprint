import Paper7.AlgebraPermissionPathRelabel
import Paper7.AlgebraPermissionCoreOrbit

/-! Extract a component endpoint order from the actual global successor.
Its first vertex has an external predecessor and its interior successors
stay in the component. These local facts force a spanning local path. -/
namespace Paper7.PermissionBridgeRestrict
open Equiv CycleCompletion PermissionPathRelabel HamiltonianClock
open scoped Classical

variable {X V:Type} [Fintype X] [DecidableEq X] [Fintype V] (e:X↪V) (G:X→X→Prop) (s t:X) (f:Spanning V)
  (inside:∀x,x≠t→∃j,f.val (e x)=e j ∧ G x j)
  (previous:∃v,(∀x,v≠e x) ∧ f.val v=e s)

noncomputable def next (x:X):=if h:x=t then s else (inside x h).choose

include inside in
omit [Fintype V] [Fintype X] in
theorem last : next e G s t f inside t=s := dif_pos rfl

include inside in
omit [Fintype V] [Fintype X] in
theorem real (x:X)(h:x≠t):f.val (e x)=e (next e G s t f inside x) ∧ G x (next e G s t f inside x):=by
  unfold next;rw [dif_neg h];exact (inside x h).choose_spec

include previous inside in
omit [Fintype V] [Fintype X] in
theorem misses (x:X)(h:x≠t):next e G s t f inside x≠s:=by
  obtain ⟨v,out,enter⟩:=previous
  intro eq
  exact out x (f.val.injective (enter.trans (((real e G s t f inside x h).1.trans (congrArg e eq)).symm)))

include previous inside in
omit [Fintype V] [Fintype X] in
theorem unique : Function.Injective (next e G s t f inside):=by
  intro x y eq
  by_cases a:x=t <;> by_cases b:y=t
  · exact a.trans b.symm
  · exact (misses e G s t f inside previous y b (eq.symm.trans (a ▸ last e G s t f inside))).elim
  · exact (misses e G s t f inside previous x a (eq.trans (b ▸ last e G s t f inside))).elim
  · exact e.injective (f.val.injective ((real e G s t f inside x a).1.trans ((congrArg e eq).trans (real e G s t f inside y b).1.symm)))

noncomputable def perm : Perm X:=Equiv.ofBijective (next e G s t f inside) ((Finite.injective_iff_bijective).mp (unique e G s t f inside previous))

include previous inside in
theorem spans : (perm e G s t f inside previous).IsCycleOn Set.univ := by
  apply HamiltonianClock.spanning _ s (fun x=>position f.val (e s) f.property (e x))
  refine ⟨(position_legal f.val (e s) f.property).1,?_⟩
  intro x ne
  have no:x≠t:=fun eq=>ne (eq ▸ last e G s t f inside)
  have step:e (perm e G s t f inside previous x)=f.val (e x):=(real e G s t f inside x no).1.symm
  change position f.val (e s) f.property (e (perm e G s t f inside previous x))=_
  rw [step]
  exact (position_legal f.val (e s) f.property).2 _ (fun z=>ne (e.injective (step.trans z)))

noncomputable def path:Endpoints G s t:=
  ⟨⟨perm e G s t f inside previous,spans e G s t f inside previous⟩,last e G s t f inside,fun x ne=>(real e G s t f inside x ne).2⟩

#print axioms path
end Paper7.PermissionBridgeRestrict
