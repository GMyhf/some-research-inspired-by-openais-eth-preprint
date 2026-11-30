import Paper7.EuclideanPlacedPrices

/-! Finite changes of each coefficient-axis basis act by mutually inverse
sitewise linear maps. This applies to the published point and to the
independent-bond network before grouping any of its legs. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts
open scoped BigOperators Classical

variable {I : Type} {K H : Type*} [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def reindex [Fintype I] {A B : Format I} (e : ∀ i, (A i).ix ≃ (B i).ix) (T : Coeff K A) : Coeff K B :=
  fun y => T (fun i => (e i).symm (y i))

theorem reindex_localImage [Fintype I] {A B : Format I} (e : ∀ i, (A i).ix ≃ (B i).ix) (T : Coeff K A) :
    localImage (fun i a b => if e i a = b then 1 else 0) T = reindex e T := by
  funext y
  let z : SignalPrice.Labels A := fun i => (e i).symm (y i)
  unfold localImage
  rw [Finset.sum_eq_single z]
  · simp [z,reindex]
  · intro a _ ne
    have bad : ¬ ∀ i, e i (a i) = y i := by
      intro equal
      apply ne
      funext i
      exact (e i).eq_symm_apply.mpr (equal i)
    rw [Fintype.prod_boole, if_neg bad, mul_zero]
  · simp

theorem reindex_price [Fintype I] (P : Placed K H) (x : I → H)
    {A B : Format I} (e : ∀ i, (A i).ix ≃ (B i).ix) (T : Coeff K A) :
    P.price x B (reindex e T) = P.price x A T := by
  rcases isEmpty_or_nonempty I with empty | present
  · letI := empty
    have constant : x = fun _ => (0 : H) := funext fun i => isEmptyElim i
    rw [constant, P.collapsed, P.collapsed]
  · letI := present
    have forward := P.monotone x (fun i a b => if e i a = b then 1 else 0) T
    have back := P.monotone x
      (fun i (b : (B i).ix) (a : (A i).ix) => if (e i).symm b = a then 1 else 0) (reindex e T)
    rw [reindex_localImage] at forward
    rw [reindex_localImage (fun i => (e i).symm)] at back
    have cancel : reindex (fun i => (e i).symm) (reindex e T) = T := by
      funext y
      simp [reindex]
    rw [cancel] at back
    exact le_antisymm forward back

#print axioms reindex_localImage
#print axioms reindex_price

end Paper7.CitedEuclidean
