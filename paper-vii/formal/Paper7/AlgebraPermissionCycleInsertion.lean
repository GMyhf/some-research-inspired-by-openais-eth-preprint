import Paper7.AlgebraExactCompletion

/-! Inserting one new vertex into a specified edge of a finite cyclic
ordering, preserving every other successor and the precise support. -/

namespace Paper7.PermissionCycleInsertion

open Finset Equiv
open scoped Classical BigOperators

variable {V : Type} [DecidableEq V]

theorem after (L : List V) (nd : L.Nodup) (x y : V) (inside : x∈L) (fresh : y∉L) :
    ∃ M : List V, M.Nodup ∧ M.toFinset=insert y L.toFinset ∧
      M.formPerm x=y ∧ M.formPerm y=L.formPerm x ∧
      ∀ z∈L, z≠x → M.formPerm z=L.formPerm z := by
  let w := L.formPerm x
  have hw : w∈L := List.formPerm_mem_iff_mem.mpr inside
  obtain ⟨a,b,eq⟩ := List.append_of_mem hw
  let tail := b++a
  have rot : L ~r (w::tail) := by
    calc L = a++w::b := eq
         _ ~r (w::b)++a := List.isRotated_append
         _ = w::tail := rfl
  have wn := rot.nodup_iff.mp nd
  have same (z:V) : z∈w::tail ↔ z∈L := rot.perm.mem_iff.symm
  have perm : (w::tail).formPerm=L.formPerm := (List.formPerm_eq_of_isRotated nd rot).symm
  have insert_ : (y::w::tail).formPerm=Equiv.swap y w*L.formPerm := by rw [List.formPerm_cons_cons,perm]
  refine ⟨y::w::tail,List.nodup_cons.mpr ⟨fun hy=>fresh ((same y).mp hy),wn⟩,?_,?_,?_,?_⟩
  · simp only [List.toFinset_cons]
    have sameSet : (w::tail).toFinset=L.toFinset := by ext z;simpa only [List.mem_toFinset] using same z
    simpa only [List.toFinset_cons] using congrArg (insert y) sameSet
  · rw [insert_,Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_right .. 
  · rw [insert_,Equiv.Perm.mul_apply,List.formPerm_apply_of_notMem fresh]
    exact Equiv.swap_apply_left .. 
  · intro z hz ne
    rw [insert_,Equiv.Perm.mul_apply]
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun eq=>fresh (eq ▸ List.formPerm_mem_iff_mem.mpr hz)
    · exact fun eq=>ne (L.formPerm.injective eq)

#print axioms after
end Paper7.PermissionCycleInsertion
