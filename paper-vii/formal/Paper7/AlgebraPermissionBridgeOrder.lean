import Paper7.AlgebraPermissionBridgeRestrict

/-! Concatenate two directed endpoint paths across their unique ordered
connector. The permutation is obtained by swapping the two closing heads. -/
namespace Paper7.PermissionBridgeOrder
open Equiv CycleCompletion PermissionPathRelabel HamiltonianClock
open scoped Classical

variable {X Y:Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (G:X→X→Prop) (H:Y→Y→Prop) (a u:X) (v d:Y)

def chain : X⊕Y→X⊕Y→Prop
  | .inl x,.inl y=>G x y
  | .inl x,.inr y=>x=u ∧ y=v
  | .inr _,.inl _=>False
  | .inr x,.inr y=>H x y

variable (p:Endpoints G a u) (q:Endpoints H v d)

def perm : Perm (X⊕Y):=swap (.inl a) (.inr v)*p.val.val.sumCongr q.val.val

omit [Fintype X] [Fintype Y] in
theorem boundary : perm G H a u v d p q (.inl u)=.inr v ∧ perm G H a u v d p q (.inr d)=.inl a:=by
  simp [perm,Perm.mul_apply,p.property.1,q.property.1]

omit [Fintype X] [Fintype Y] in
theorem left (x:X)(ne:x≠u):perm G H a u v d p q (.inl x)=.inl (p.val.val x):=by
  have notA:p.val.val x≠a:=fun eq=>ne (p.val.val.injective (eq.trans p.property.1.symm))
  simp [perm,Perm.mul_apply,swap_apply_of_ne_of_ne,notA]

omit [Fintype X] [Fintype Y] in
theorem right (x:Y)(ne:x≠d):perm G H a u v d p q (.inr x)=.inr (q.val.val x):=by
  have notV:q.val.val x≠v:=fun eq=>ne (q.val.val.injective (eq.trans q.property.1.symm))
  simp [perm,Perm.mul_apply,swap_apply_of_ne_of_ne,notV]

noncomputable def idx : X⊕Y→ℕ:=Sum.elim (position p.val.val a p.val.property) (fun y=>Fintype.card X+position q.val.val v q.val.property y)

theorem spans : (perm G H a u v d p q).IsCycleOn Set.univ:=by
  apply HamiltonianClock.spanning _ (.inl a) (idx G H a u v d p q)
  refine ⟨(position_legal p.val.val a p.val.property).1,?_⟩
  rintro (x|y) ne
  · by_cases eq:x=u
    · subst x;rw [(boundary G H a u v d p q).1]
      change Fintype.card X+position q.val.val v q.val.property v=position p.val.val a p.val.property u+1
      rw [(position_legal q.val.val v q.val.property).1,Nat.add_zero,PermissionCoreOrbit.last p.val a u p.property.1]
    · rw [left G H a u v d p q x eq]
      apply (position_legal p.val.val a p.val.property).2
      exact fun z=>eq (p.val.val.injective (z.trans p.property.1.symm))
  · have eq:y≠d:=fun z=>ne (z ▸ (boundary G H a u v d p q).2)
    rw [right G H a u v d p q y eq]
    change Fintype.card X+position q.val.val v q.val.property (q.val.val y)=Fintype.card X+position q.val.val v q.val.property y+1
    rw [(position_legal q.val.val v q.val.property).2 _ (fun z=>eq (q.val.val.injective (z.trans q.property.1.symm)))];omega

noncomputable def join : Endpoints (chain G H u v) (.inl a) (.inr d):=by
  refine ⟨⟨perm G H a u v d p q,spans G H a u v d p q⟩,(boundary G H a u v d p q).2,?_⟩
  rintro (x|y) ne
  · by_cases eq:x=u
    · subst x;change chain G H u v _ (perm G H a u v d p q _);rw [(boundary G H a u v d p q).1];exact ⟨rfl,rfl⟩
    · change chain G H u v _ (perm G H a u v d p q _);rw [left G H a u v d p q x eq];exact p.property.2 x eq
  · have neq:y≠d:=fun e=>ne (congrArg Sum.inr e)
    change chain G H u v _ (perm G H a u v d p q _);rw [right G H a u v d p q y neq];exact q.property.2 y neq

#print axioms join
end Paper7.PermissionBridgeOrder
