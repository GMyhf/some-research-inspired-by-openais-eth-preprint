import Paper7.AlgebraGeometricLogConsequences
import Paper7.AlgebraGridAdaptive

/-! The simultaneous trace cap is a numerical upper bound. The same
digit domain derived from (3) is used by the surjective selector, all
trace shadows and their exact grid/table consequences. -/
noncomputable section
namespace Paper7.SmallBall.GeometricBudget
open scoped BigOperators
variable {O A K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

theorem extraction {ι : Type*} [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T b h pr J : ℕ) (hh : 0 < h) (ms : List ℕ) (hp : b*ms.length+(h-1)+T ≤ pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (P : ι → Indices ms → K) (H : Indices ms → A)
    (sel : Inputs (DVRWord O T) ms → ι) (realized : Function.Surjective sel)
    (out : Inputs (DVRWord O T) ms → K)
    (shadow : ∀ x, DivAt (φ π) pr
      (eval (fun z => algebraMap A K ((φ π)^b*φ (lift z))) ms (P (sel x)) x-out x))
    (correct : ∀ x, DivAt (φ π) pr
      (out x - algebraMap A K (eval (fun z => (φ π)^b*φ (lift z)) ms H x)))
    (hJ:0<J) (cap:Fintype.card ι≤J)
    (digits:T=threshold (Nat.card (IsLocalRing.ResidueField O)) ms.length J) :
    ∃ (r : ι) (_ : ∃ x, sel x = r), ∀ j, ∃ a : A,
      P r j = algebraMap A K (H j+(φ π)^h*a) := by
  apply adaptive_fractional_extraction φ hπ hφ T b h pr hh ms hp lift hlift P H sel realized out shadow correct
  rw [digits]
  apply within _ hJ _ _ cap
  letI:=Fintype.ofFinite (IsLocalRing.ResidueField O)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end Paper7.SmallBall.GeometricBudget
namespace Paper7.Grid
open TreeDescent GraphTensor SmallBall
open scoped BigOperators
theorem logarithmic_grid_width {O A K ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (n Q T b pr J : ℕ) (hn : 1≤n) (hQ : 2≤Q) (hp : b*(n+1)^2+T≤pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (P : ι → Indices (slotSizes n Q) → K) (pres : ∀i, TreePresentation K n Q (P i))
    (sel : Inputs (DVRWord O T) (slotSizes n Q) → ι) (realized : Function.Surjective sel)
    (out : Inputs (DVRWord O T) (slotSizes n Q) → K)
    (shadow : ∀ x, DivAt (φ π) pr
      (eval (fun z => algebraMap A K ((φ π)^b*φ (lift z))) (slotSizes n Q) (P (sel x)) x-out x))
    (correct : ∀ x, DivAt (φ π) pr
      (out x - algebraMap A K (eval (fun z => (φ π)^b*φ (lift z))
        (slotSizes n Q) (targetTensor A n Q) x)))
    (hJ:0<J) (cap:Fintype.card ι≤J)
    (digits:T=GeometricBudget.threshold (Nat.card (IsLocalRing.ResidueField O)) ((n+1)^2) J) :
    ∃ (i : ι) (_ : ∃ x, sel x=i) (p : Path (pres i).tree), p.proper ∧
      Q^((n+1) ⌈/⌉ 3) ≤ p.branch.width ∧ p.branch.width ≤ (pres i).tree.tableEntries := by
  apply adaptive_grid_width φ hπ hφ n Q T b pr hn hQ hp lift hlift P pres sel realized out shadow correct
  rw [digits]
  apply GeometricBudget.within _ hJ _ _ cap
  letI:=Fintype.ofFinite (IsLocalRing.ResidueField O)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card
end Paper7.Grid
#print axioms Paper7.SmallBall.GeometricBudget.extraction
#print axioms Paper7.Grid.logarithmic_grid_width
