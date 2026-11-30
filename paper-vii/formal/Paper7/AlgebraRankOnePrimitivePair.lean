import Paper7.FinitePrecisionProductRawPrimitive
import Paper7.FinitePrecisionRadixGrid

/-! The rank-one application of A5 on the original independent raw table entries.
The homogeneous degree survives coefficient reduction. The numerical quotient
agrees with contraction on its exact promise, while the mixed-radix test with
both digit addresses zero witnesses failure of this denominator on the full grid. -/

noncomputable section
namespace Paper7.ProductContraction.RawPrimitive
open MvPolynomial
open scoped BigOperators Classical

variable {E L U A R S : Type} [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U]
  [Fintype A] [DecidableEq A] [CommSemiring R] [CommSemiring S]

theorem least_after_reduction [Nontrivial S] (l : E → L) (u : E → U) (a : A)
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v))
    (φ : R →+* S) (j : ℕ) :
    homogeneousComponent j (MvPolynomial.map φ (den (A := A) l u)) ≠ 0 ↔
      j = degree_ E L U := by
  rw [reduction]
  have hom := homogeneous (A := A) (R := S) l u hl hu
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hom)]
  split_ifs with eq
  · exact iff_of_true (nonzero (R := S) l u a) eq
  · simp [eq]

omit [DecidableEq A] in
theorem zero_value (l : E → L) (u : E → U)
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v))
    (positive : 0 < degree_ E L U) :
    eval (0 : RawPair l u A → R) (den l u) = 0 := by
  rw [eval_zero, constantCoeff_eq]
  apply (homogeneous (R := R) l u hl hu).coeff_eq_zero
  simpa using Nat.ne_of_lt positive

theorem values (l : E → L) (u : E → U) (T : Tables l A R) (W : Tables u A R) :
    eval (rawValue l u T W) (num l u) = numerator l u T W ∧
    eval (rawValue l u T W) (den l u) = denominator l u T W := by
  have left : mapTables l (eval (rawValue l u T W)) (entries l Sum.inl) = T := by
    funext v x
    exact eval_X _
  have right : mapTables u (eval (rawValue l u T W)) (entries u Sum.inr) = W := by
    funext v x
    exact eval_X _
  exact ⟨by rw [num, map_numerator, left, right], by rw [den, map_denominator, left, right]⟩

theorem quotient {K : Type} [Field K] (l : E → L) (u : E → U)
    (T : Tables l A K) (W : Tables u A K)
    (hT : ∀ v, ProductTable (T v)) (hW : ∀ v, ProductTable (W v))
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v))
    (tT : ∀ v, total (T v) ≠ 0) (tW : ∀ v, total (W v) ≠ 0) :
    let x := rawValue l u T W
    eval x (den l u) ≠ 0 ∧ eval x (num l u) / eval x (den l u) = partition l u T W := by
  obtain ⟨hn, hd⟩ := values l u T W
  dsimp only
  rw [hn, hd]
  have d : denominator l u T W ≠ 0 := by
    unfold denominator sideDen
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (tT v)))
      (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (tW v)))
  exact ⟨d, (div_eq_iff d).mpr ((marginal_contraction l u T W hT hW hl hu).trans (mul_comm _ _))⟩

omit [DecidableEq A] in
theorem grid_zero {O : Type} [CommRing O] (l : E → L) (u : E → U)
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v))
    (positive : 0 < degree_ E L U) (q : ℕ) (hq : 1 < q) (π : O)
    (digit : Fin q → O) (b k budget : ℕ) :
    ∃ i j : RawPair l u A → ℕ, (∀ s, i s < q ^ k) ∧ (∑ s, j s) ≤ budget ∧
      eval (fun s => π ^ b * (RadixGrid.node q hq π digit (i s) +
        π ^ k * RadixGrid.node q hq π digit (j s))) (den l u) = 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => Nat.pow_pos (by omega), by simp, ?_⟩
  have node0 : RadixGrid.node q hq π digit 0 = 0 := by rw [RadixGrid.node]; simp
  simpa only [node0, mul_zero, add_zero] using
    zero_value (A := A) (R := O) l u hl hu positive

end Paper7.ProductContraction.RawPrimitive

#print axioms Paper7.ProductContraction.RawPrimitive.least_after_reduction
#print axioms Paper7.ProductContraction.RawPrimitive.quotient
#print axioms Paper7.ProductContraction.RawPrimitive.grid_zero
