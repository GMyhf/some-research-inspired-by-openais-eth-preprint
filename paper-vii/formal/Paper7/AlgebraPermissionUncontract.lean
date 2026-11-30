import Paper7.AlgebraExactCompletion

/-! Insert a vertex into a designated edge of an actual spanning
permutation. This version changes types, for undoing a contraction of a
compulsory directed edge. Every preserved and new successor is identified. -/

namespace Paper7.PermissionUncontract

open Equiv Equiv.Perm CycleCompletion
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

theorem embed (b : X) (a : CycleCompletion.Except b) (size : 2≤Fintype.card X) (p : Spanning (CycleCompletion.Except b)) :
    ∃ f : Spanning X, f.val a.val=b ∧ f.val b=(p.val a).val ∧
      ∀ x : CycleCompletion.Except b, x≠a → f.val x.val=(p.val x).val := by
  obtain ⟨f,h⟩ := (remove_bijective b size).surjective (p.val a,p)
  have fb : f.val b=(p.val a).val := congrArg (fun t : CycleCompletion.Except b × Spanning (CycleCompletion.Except b)=>t.1.val) h
  have identity (x : CycleCompletion.Except b) : swap b (f.val b) (f.val x.val)=(p.val x).val :=
    congrArg (fun t : CycleCompletion.Except b × Spanning (CycleCompletion.Except b)=>(t.2.val x).val) h
  have converted (x : CycleCompletion.Except b) : f.val x.val=swap b (f.val b) (p.val x).val := by
    rw [←identity]
    simp
  refine ⟨f,?_,fb,fun x neq=>?_⟩
  · rw [converted,←fb,swap_apply_right]
  · rw [converted,fb]
    exact swap_apply_of_ne_of_ne (p.val x).property
      (fun h=>neq (p.val.injective (Subtype.ext h)))

#print axioms embed

end Paper7.PermissionUncontract
