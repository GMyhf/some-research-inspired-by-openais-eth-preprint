import Paper7.AlgebraPermissionCycleInsertion

/-! Indexed paths and the actual reversal operation used by the general
minimum-degree Hamiltonian-cycle argument. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical

variable {V : Type} (R : V → V → Prop) {m : ℕ}

def Path (f : Fin m ↪ V) : Prop :=
  ∀ i : ℕ, ∀ h : i+1<m, R (f ⟨i,by omega⟩) (f ⟨i+1,h⟩)

def Cycle [NeZero m] (f : Fin m ↪ V) : Prop := ∀ i, R (f i) (f (i+1))

def push (f : Fin m ↪ V) (v : V) (fresh : ∀ i, v≠f i) : Fin (m+1) ↪ V where
  toFun := Fin.cons v f
  inj' := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (fresh j h)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim (fresh i h.symm)
      | succ j => exact congrArg Fin.succ (f.injective h)

theorem push_path (f : Fin m ↪ V) (v : V) (fresh : ∀ i, v≠f i)
    (old : Path R f) (first : ∀ h : 0<m, R v (f ⟨0,h⟩)) :
    Path R (push f v fresh) := by
  intro i hi
  cases i with
  | zero => exact first (by omega)
  | succ i => exact old i (by omega)

def reverse (f : Fin m ↪ V) : Fin m ↪ V := (Fin.revPerm.toEmbedding).trans f

theorem reverse_path (symmetric : Symmetric R) (f : Fin m ↪ V) (old : Path R f) :
    Path R (reverse f) := by
  intro i hi
  have h := symmetric (old (m-2-i) (by omega))
  change R (f (Fin.rev ⟨i,by omega⟩)) (f (Fin.rev ⟨i+1,hi⟩))
  convert h using 1 <;> apply congrArg f <;> apply Fin.ext <;> simp only [Fin.val_rev] <;> omega

#print axioms push_path
#print axioms reverse_path
end Paper7.PermissionDirac
