import Paper7.GlobalParityHamiltonianHard
import Mathlib.GroupTheory.Perm.Option

/-! Insertion immediately before one vertex in every cycle. The added
vertex is forced, and removal is inverse on the actual selected tours. -/
noncomputable section
namespace Paper7.GlobalParitySubdivideTour
open Equiv Equiv.Perm
variable {A B:Type} [Finite A]
theorem travel (f:Perm A) (g:Perm B) (p:A→B) (step:∀x,g.SameCycle (p x) (p (f x)))
    {x y:A} (h:f.SameCycle x y):g.SameCycle (p x) (p y):=by
  obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq
  clear h
  induction n with
  | zero=>simpa only [pow_zero,Perm.one_apply] using SameCycle.refl g (p x)
  | succ n ih=>
    rw [pow_succ',Perm.mul_apply];exact ih.trans (step _)
variable [DecidableEq A]
def extended (f:Perm A) (a:A):Perm (Option A):=decomposeOption.symm (some a,f)
omit [Finite A] in
theorem first (f:Perm A) (a:A):extended f a none=some a:=by simp [extended,decomposeOption]
omit [Finite A] in
theorem old (f:Perm A) (a x:A):extended f a (some x)=if f x=a then none else some (f x):=by
  change swap none (some a) (some (f x))=_;by_cases h:f x=a
  · rw [if_pos h,h,swap_apply_right]
  · rw [if_neg h,swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
theorem cycles (f:Perm A) (a:A):(extended f a).IsCycleOn Set.univ↔f.IsCycleOn Set.univ:=by
  let g:=extended f a
  let collapse:Option A→A:=fun x=>x.getD a
  have down (x:Option A):f.SameCycle (collapse x) (collapse (g x)):=by
    cases x with
    | none=>rw [show g none=some a from first ..];exact SameCycle.refl f a
    | some x=>
      rw [show g (some x)=_ from old f a x];split
      · next h=>change f.SameCycle x a;rw [←h];exact (SameCycle.refl f x).apply_right
      · exact (SameCycle.refl f x).apply_right
  have up (x:A):g.SameCycle (some x) (some (f x)):=by
    have z: g.SameCycle (some x) (g (some x)):=(SameCycle.refl g _).apply_right
    rw [show g (some x)=_ from old f a x] at z
    split at z
    · next hit=>rw [hit,←show g none=some a from first ..];exact z.apply_right
    · exact z
  constructor
  · intro c;refine ⟨f.bijective.bijOn_univ,?_⟩;intro x _ y _
    exact travel g f collapse down (c.2 (Set.mem_univ (some x)) (Set.mem_univ (some y)))
  · intro c;refine ⟨g.bijective.bijOn_univ,?_⟩;intro x _ y _
    have all (x y:A):g.SameCycle (some x) (some y):=travel f g some up (c.2 (Set.mem_univ _) (Set.mem_univ _))
    have edge:g.SameCycle none (some a):=by rw [←show g none=some a from first ..];exact (SameCycle.refl g _).apply_right
    cases x with
    | none=>cases y with | none=>exact SameCycle.refl _ _ | some y=>exact edge.trans (all a y)
    | some x=>cases y with | none=>exact (all x a).trans edge.symm | some y=>exact all x y
def graph (G:A→A→Bool) (a:A):Option A→Option A→Bool
  | none,none=>false
  | none,some y=>decide (y=a)
  | some x,none=>G x a
  | some x,some y=>decide (y≠a) && G x y
abbrev Tours {V:Type} (G:V→V→Bool):={f:Perm V//f.IsCycleOn Set.univ ∧ ∀x,G x (f x)=true}
omit [Finite A] in
theorem edges (G:A→A→Bool) (a:A) (f:Perm A):
    (∀v,graph G a v (extended f a v)=true) ↔ ∀x,G x (f x)=true:=by
  constructor
  · intro h x;have z:=h (some x);rw [old] at z;split at z
    · next k=>rw [k];exact z
    · next k=>simpa only [graph,decide_eq_true k,Bool.true_and] using z
  · intro h v;cases v with
    | none=>simp [first,graph]
    | some x=>
      rw [old];split
      · next k=>change G x a=true;rw [←k];exact h x
      · next k=>simp [graph,k,h]
def lift (G:A→A→Bool) (a:A):Tours G≃Tours (graph G a) where
  toFun z:=⟨extended z.val a,(cycles _ _).mpr z.property.1,(edges _ _ _).mpr z.property.2⟩
  invFun z:=by
    have start:z.val none=some a:=by
      have h:=z.property.2 none
      cases p:z.val none with
      | none=>rw [p] at h;contradiction
      | some x=>rw [p] at h;exact congrArg some (of_decide_eq_true h)
    have same:extended (removeNone z.val) a=z.val:=by
      apply decomposeOption.injective;rw [extended,Equiv.apply_symm_apply];exact Prod.ext start.symm rfl
    exact ⟨removeNone z.val,(cycles _ _).mp (same.symm ▸ z.property.1),(edges _ _ _).mp (same.symm ▸ z.property.2)⟩
  left_inv z:=by apply Subtype.ext;exact congrArg Prod.snd (decomposeOption.apply_symm_apply (some a,z.val))
  right_inv z:=by
    apply Subtype.ext;apply decomposeOption.injective
    change decomposeOption (decomposeOption.symm _)=(z.val none,removeNone z.val);rw [Equiv.apply_symm_apply]
    change (some a,removeNone z.val)=(z.val none,removeNone z.val)
    apply congrArg (fun j:Option A=>(j,removeNone z.val))
    have h:=z.property.2 none
    cases p:z.val none with
    | none=>rw [p] at h;contradiction
    | some x=>rw [p] at h;exact congrArg some (of_decide_eq_true h).symm
#print axioms cycles
#print axioms lift
end Paper7.GlobalParitySubdivideTour
end
