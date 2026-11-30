import Paper7.AlgebraPermissionReservedForest

/-! Canonically match two spanning cycles at a specified first vertex.
The predecessor of the first vertex is matched as well. -/
namespace Paper7.PermissionCoreOrbit

open Equiv Finset CycleCompletion HamiltonianClock
open scoped Classical

variable {X:Type} [Fintype X] (z f:Spanning X) (a:X)

noncomputable def align : Perm X :=
  (orbit z.val a z.property).symm.trans (orbit f.val a f.property)

theorem on (x:X) : align z f a x=(f.val^(position z.val a z.property x)) a := rfl

theorem first : align z f a a=a := by rw [on,(position_legal z.val a z.property).1,pow_zero,Perm.one_apply]

theorem last (x:X) (eq:z.val x=a) : position z.val a z.property x+1=Fintype.card X := by
  let j:=position z.val a z.property x
  have next:(z.val^(j+1)) a=a := by rw [pow_succ',Perm.mul_apply,orbit_position,eq]
  have cyc:z.val.IsCycleOn (univ:Finset X):=by simpa using z.property
  have dvd:Fintype.card X∣j+1:=by simpa using (cyc.pow_apply_eq (mem_univ a)).mp next
  have hi:=position_lt z.val a z.property x
  have le:=Nat.le_of_dvd (Nat.succ_pos j) dvd
  dsimp only [j] at le
  omega

theorem step (x:X) : align z f a (z.val x)=f.val (align z f a x) := by
  by_cases same:z.val x=a
  · rw [same,first,on,←Perm.mul_apply,←pow_succ',last z a x same]
    have c:f.val.IsCycleOn (univ:Finset X):=by simpa using f.property
    simpa using (c.pow_card_apply (mem_univ a)).symm
  · rw [on,(position_legal z.val a z.property).2 x same,pow_succ',Perm.mul_apply,on]

theorem finish (d:X) (Z:z.val d=a) (F:f.val d=a) : align z f a d=d := by
  apply f.val.injective
  rw [←step,Z,first,F]

theorem escape {V:Type} [Fintype V] (s:Spanning V) (R:Finset V) (origin:R) (proper:R≠univ) :
    ∃x∈R,s.val x∉R := by
  by_contra! no
  have iter (n:ℕ): (s.val^n) origin.val∈R:=by
    induction n with
    | zero=>simp
    | succ j ih=>rw [pow_succ',Perm.mul_apply];exact no _ ih
  apply proper
  apply eq_univ_of_forall
  intro x
  rw [←orbit_position s.val origin.val s.property x]
  exact iter _

#print axioms step
#print axioms finish
#print axioms escape
end Paper7.PermissionCoreOrbit
