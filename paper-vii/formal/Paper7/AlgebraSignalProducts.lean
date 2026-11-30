import Paper7.AlgebraSignalPrice

/-! Local regrouping of finitely many independent resource tensors, with
an actual label tuple at each site and no charge for regrouping. -/

namespace Paper7.SignalPrice

open Finset MaskRank
open scoped BigOperators

variable {S : Type} [Fintype S] {X Y : Format S}

theorem change_axes (P : Spectral S) (e : ∀s,(X s).ix ≃ (Y s).ix) (T : Array X) :
    P.value Y (fun y => T (fun s => (e s).symm (y s))) ≤ P.value X T := by
  classical
  have h := P.restrict (fun s a b => if e s a=b then 1 else 0) T
  rw [map_functions] at h
  have he : forward (fun x s => e s (x s)) T = fun y => T (fun s => (e s).symm (y s)) := by
    funext y
    let z : Labels X := fun s => (e s).symm (y s)
    have iff' (x : Labels X) : (fun s => e s (x s))=y ↔ x=z := by
      constructor
      · intro h
        funext s
        exact (e s).injective (by simpa [z] using congrFun h s)
      · rintro rfl
        funext s; simp [z]
    simp [forward,iff',z]
  rwa [he] at h

noncomputable def group {n : ℕ} (X : Fin n → Format S) : Format S := fun s => ⟨(i : Fin n) → (X i s).ix,inferInstance⟩

noncomputable def grouped {n : ℕ} (X : Fin n → Format S) (T : ∀i,Array (X i)) : Array (group X) :=
  fun y => ∏i,T i (fun s => y s i)

private def emptyAxes (X : Fin 0 → Format S) (s : S) : trivial.ix ≃ (group X s).ix where
  toFun _ := fun i => i.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => i.elim0

private def splitAxes {n : ℕ} (X : Fin (n+1) → Format S) (s : S) :
    (pair (X 0 s) (group (fun i => X i.succ) s)).ix ≃ (group X s).ix where
  toFun z := Fin.cons z.1 z.2
  invFun f := (f 0,fun i => f i.succ)
  left_inv _ := rfl
  right_inv _f := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The resources may have different local shapes and may include unused
sites. This theorem exhibits the sitewise tuple regrouping. -/
theorem grouped_bound (P : Spectral S) (n : ℕ) (X : Fin n → Format S) (T : ∀i,Array (X i)) :
    P.value _ (grouped X T) ≤ ∏i,P.value _ (T i) := by
  induction n with
  | zero =>
    have h := change_axes P (emptyAxes X) (fun _ => (1:F₂))
    simpa [grouped,P.unit] using h
  | succ n ih =>
    let F := fun i : Fin n => X i.succ
    let R := fun i : Fin n => T i.succ
    have h := change_axes P (splitAxes X) (tensor (T 0) (grouped F R))
    have h' : grouped X T=fun y => (tensor (T 0) (grouped F R)) (fun s => (splitAxes X s).symm (y s)) := by
      funext y; simp [grouped,Fin.prod_univ_succ,tensor,splitAxes,F,R]
    rw [h',Fin.prod_univ_succ]
    exact h.trans ((P.product _ _).trans_le (mul_le_mul_of_nonneg_left (ih F R) (P.nonneg _ _)))

#print axioms change_axes
#print axioms grouped_bound

end Paper7.SignalPrice
