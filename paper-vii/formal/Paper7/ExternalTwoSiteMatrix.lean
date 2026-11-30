import Paper7.AlgebraEuclideanNetwork

/-! The two-site special case of (8) from ordinary matrix factorization,
over any field and for empty or zero-rank formats as well. -/

noncomputable section

namespace Paper7.ExternalPrice.TwoSite

open scoped BigOperators Classical

variable {L R K : Type*} [Fintype L] [Fintype R] [Field K]

omit [Fintype L] in
private theorem factored {M : Matrix L R K} {D : Type*} [Fintype D]
    (A : Matrix L D K) (B : Matrix D R K) (eq : A * B = M) : M.rank ≤ Fintype.card D := by
  rw [← eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width A)

theorem sum_rank (M N : Matrix L R K) : (M + N).rank ≤ M.rank + N.rank := by
  obtain ⟨A,B,h⟩ := EuclideanCuts.rank_factors M M.rank le_rfl
  obtain ⟨C,D,k⟩ := EuclideanCuts.rank_factors N N.rank le_rfl
  let U : Matrix L (Fin M.rank ⊕ Fin N.rank) K := fun l => Sum.elim (A l) (C l)
  let V : Matrix (Fin M.rank ⊕ Fin N.rank) R K := Sum.elim B D
  have eq : U * V = M + N := by
    ext l r
    change (∑ i, U l i * V i r) = _
    rw [Fintype.sum_sum_type]
    change (A * B) l r + (C * D) l r = M l r + N l r
    rw [h,k]
  simpa using factored U V eq

theorem matching_rank (M N : Matrix L R K) :
    Matrix.rank (show Matrix L R K from fun l r => M l r * N l r) ≤ M.rank * N.rank := by
  obtain ⟨A,B,h⟩ := EuclideanCuts.rank_factors M M.rank le_rfl
  obtain ⟨C,D,k⟩ := EuclideanCuts.rank_factors N N.rank le_rfl
  let U : Matrix L (Fin M.rank × Fin N.rank) K := fun l i => A l i.1 * C l i.2
  let V : Matrix (Fin M.rank × Fin N.rank) R K := fun i r => B i.1 r * D i.2 r
  have eq : U * V = fun l r => M l r * N l r := by
    ext l r
    change (∑ i, U l i * V i r) = M l r * N l r
    calc
      _ = (A * B) l r * (C * D) l r := by
        rw [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (A l i * C l j) * (B i r * D j r) = (A l i * B i r) * (C l j * D j r)
        ring
      _ = _ := by rw [h,k]
  simpa using factored U V eq

theorem finite_sum_rank {J : Type*} (t : Finset J) (M : J → Matrix L R K) :
    (∑ j ∈ t,M j).rank ≤ ∑ j ∈ t,(M j).rank := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (sum_rank _ _).trans (Nat.add_le_add_left ih _)

#print axioms finite_sum_rank
#print axioms matching_rank

end Paper7.ExternalPrice.TwoSite
