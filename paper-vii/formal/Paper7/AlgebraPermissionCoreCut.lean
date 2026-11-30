import Paper7.AlgebraPermissionCoreSegment

/-! Cutting the actual substituted tour gives one endpoint path and
inserting it recovers the entire tour. -/
namespace Paper7.PermissionCoreCut

open Equiv Finset CycleCompletion PermissionCoreSegment HamiltonianClock
open scoped Classical

variable {V:Type} [Fintype V] [DecidableEq V] {s:Spanning V} {R:Finset V} {a d:R}

abbrev Tours (s:Spanning V) (G:R→R→Prop) (d:R) :=
  {f:Spanning V // ∀x,allowed s G d x (f.val x)}

variable (base:Segment s R a d) (G:R→R→Prop) (f:Tours s G d)

omit [Fintype V] [DecidableEq V] in
theorem given (x:R) (h:x≠d) : ∃v:R,v.val=f.val.val x.val ∧ G x v := by
  have mine:internal R d x.val:=⟨x.property,fun e=>h (Subtype.ext e)⟩
  exact (dif_pos mine).mp (f.property x.val)

omit [Fintype V] [DecidableEq V] in
theorem outside (x:V) (h:¬internal R d x) : f.val.val x=s.val x :=
  (dif_neg h).mp (f.property x)

noncomputable def next (x:R) := if e:x=d then a else (given G f x e).choose

omit [Fintype V] in
theorem close : next (a:=a) G f d=a := dif_pos rfl

omit [Fintype V] in
theorem actual (x:R) (h:x≠d) : (next (a:=a) G f x).val=f.val.val x.val ∧ G x (next (a:=a) G f x) := by
  unfold next
  rw [dif_neg h]
  exact (given G f x h).choose_spec

include base in
theorem misses (x:R) (h:x≠d) : next (a:=a) G f x≠a := by
  intro eq
  have q : f.val.val (s.val.symm a.val)=a.val := (outside G f _ (fun hi=>enters base hi.1)).trans (s.val.apply_symm_apply _)
  have same : f.val.val x.val=a.val := (actual G f x h).1.symm.trans (congrArg Subtype.val eq)
  exact enters base ((f.val.val.injective (same.trans q.symm)) ▸ x.property)

include base in
theorem oneToOne : Function.Injective (next (a:=a) G f) := by
  intro x y eq
  by_cases dx:x=d <;> by_cases dy:y=d
  · exact dx.trans dy.symm
  · exact (misses base G f y dy (eq.symm.trans (dx ▸ close G f))).elim
  · exact (misses base G f x dx (eq.trans (dy ▸ close G f))).elim
  · exact Subtype.ext (f.val.val.injective (((actual G f x dx).1.symm.trans (congrArg Subtype.val eq)).trans (actual G f y dy).1))

noncomputable def perm : Perm R := Equiv.ofBijective (next (a:=a) G f)
  ((Finite.injective_iff_bijective).mp (oneToOne base G f))

theorem spans : (perm base G f).IsCycleOn Set.univ := by
  let clock(x:R):=position f.val.val a.val f.val.property x.val
  apply spanning (perm base G f) a clock
  refine ⟨(position_legal f.val.val a.val f.val.property).1,?_⟩
  intro x ne
  have n:x≠d:=fun eq=>ne (eq ▸ close G f)
  have real : ((perm base G f) x).val=f.val.val x.val := (actual G f x n).1
  have out : f.val.val x.val≠a.val:=fun eq=>ne (Subtype.ext (real.trans eq))
  dsimp only [clock]
  rw [real]
  exact (position_legal f.val.val a.val f.val.property).2 _ out

noncomputable def path : Path G a d := ⟨⟨perm base G f,spans base G f⟩,close G f,fun x h=>(actual G f x h).2⟩

theorem recover : insertPath base G (path base G f)=f.val := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases h:internal R d x
  · let t:R:=⟨x,h.1⟩
    have ne:t≠d:=fun eq=>h.2 (congrArg Subtype.val eq)
    exact (inner base G _ t ne).trans (actual G f t ne).1
  · exact (outer base G _ x h).trans (outside G f x h).symm

noncomputable def equiv : Path G a d≃Tours s G d where
  toFun p:=⟨insertPath base G p,legal base G p⟩
  invFun f:=path base G f
  left_inv p:=by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases eq:x=d
    · subst x;exact (close G _).trans p.property.1.symm
    · let T:Tours s G d:=⟨insertPath base G p,legal base G p⟩
      exact Subtype.ext (((actual (a:=a) G T x eq).1).trans (inner base G p x eq))
  right_inv f:=Subtype.ext (recover base G f)

#print axioms spans
#print axioms recover
#print axioms equiv
end Paper7.PermissionCoreCut
