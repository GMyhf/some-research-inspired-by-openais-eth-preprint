import Paper7.NewtonDenseTransform

/-! The indexed input is the finite rectangular word table in P1. The whole
transform uses each supplied observation once and preserves all modular words. -/

namespace Paper7.DenseNewton

open scoped BigOperators
open Paper7.FinitePrecision

def shape : (r : ℕ) → (Fin r → ℕ) → List ℕ
  | 0, _ => []
  | r+1, n => n 0 :: shape r (fun i => n i.succ)

def address : (r : ℕ) → (n : Fin r → ℕ) → Point (shape r n) ≃ Box n
  | 0, n =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ()
      left_inv := fun i => by cases i; rfl
      right_inv := fun x => funext (fun i => Fin.elim0 i) }
  | r+1, n =>
    (Equiv.prodCongr (Equiv.refl (Fin (n 0))) (address r (fun i => n i.succ))).trans
      (Fin.consEquiv (fun i => Fin (n i)))

theorem address_kernel (r : ℕ) (n : Fin r → ℕ) (k j : Point (shape r n)) :
    kernel (shape r n) k j = ∏ i, differenceWeight ((address r n k) i) ((address r n j) i) := by
  induction r with
  | zero => simp [shape, kernel]
  | succ r ih =>
    rcases k with ⟨k, ks⟩
    rcases j with ⟨j, js⟩
    rw [Fin.prod_univ_succ]
    change differenceWeight k j * kernel (shape r (fun i => n i.succ)) ks js =
      differenceWeight k j * ∏ i, differenceWeight ((address r (fun i => n i.succ) ks) i) ((address r (fun i => n i.succ) js) i)
    rw [ih]

theorem shape_size (r : ℕ) (n : Fin r → ℕ) :
    (shape r n).prod = ∏ i, n i ∧ (shape r n).sum = ∑ i, n i := by
  induction r with
  | zero => simp [shape]
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simpa only [shape, List.prod_cons, List.sum_cons] using
      And.intro (congrArg (n 0 * ·) (ih (fun i => n i.succ)).1)
        (congrArg (n 0 + ·) (ih (fun i => n i.succ)).2)

def differences (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (f : Box n → Word p) :=
  let input := sample (shape r n) (fun j => (⟨f (address r n j), 1⟩ : Work (Word p)))
  let result := transform (shape r n) input.value
  (input.operations, result)

theorem original_differences (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (f : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀ x, (lift x : Word p) = f x) :
    let a := differences r n p f
    a.1 = ∏ i, n i ∧ a.2.operations ≤ (∏ i, n i) * ∑ i, n i ∧
      ∀ k, entry (shape r n) a.2.value ((address r n).symm k) = (mixedDifference lift k : Word p) := by
  dsimp only [differences]
  refine ⟨?_, ?_, ?_⟩
  · rw [sample_operations _ _ 1 (fun _ => rfl), Nat.mul_one, (shape_size r n).1]
  · exact (transform_operations ..).trans_eq (by rw [(shape_size r n).1, (shape_size r n).2])
  · intro k
    rw [transform_value]
    simp only [sample_entry, address_kernel, Equiv.apply_symm_apply]
    change (∑ j : Point (shape r n),
      ((∏ i, differenceWeight (k i) ((address r n j) i) : ℤ) : Word p) *
        f (address r n j)) = _
    unfold mixedDifference
    push_cast
    rw [← (address r n).sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [h]

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.address_kernel
#print axioms Paper7.DenseNewton.original_differences
