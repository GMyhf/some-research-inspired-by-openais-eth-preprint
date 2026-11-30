import Paper7.AlgebraicFamilies

namespace Paper7.AlgebraicFamilies

open MvPolynomial TreeDescent PolynomialBounds ArithmeticProjection
open scoped BigOperators Classical

variable {K : Type} [Field K]

def zeroWitness (f : Family K) (c : ∀ n,Circuit K (f.Var n) Unit) : Witness f where
  Aux _ := Empty
  finite _ := inferInstance
  circuit n := ArithmeticProjection.circuit (fun i => Sum.inl (Sum.inl i)) (c n)

theorem VP_in_VNP {f : Family K} (h : VP f) : VNP f := by
  obtain ⟨hp,c,hc,he⟩ := h
  refine ⟨hp,zeroWitness f c,?_,?_,?_,?_⟩
  · simpa only [zeroWitness,Fintype.card_empty] using PolynomialBounds.const 0
  · simpa only [zeroWitness,ArithmeticProjection.cost] using hc
  · apply PolynomialBounds.mono (g:=fun n => (f.polynomial n).totalDegree) _ hp.2
    intro n
    change ((ArithmeticProjection.circuit (fun i : f.Var n => Sum.inl (Sum.inl i)) (c n)).evalMap C X ()).totalDegree≤_
    rw [ArithmeticProjection.correct,he,ArithmeticProjection.rename]
    exact totalDegree_rename_le Sum.inl _
  · intro n
    change (∑ _y : Empty → Bool,(c n).evalMap C X ())=f.polynomial n
    simp [he]

theorem complete_iff_equality {f : Family K} (hc : Complete f) : VP f ↔ Equality K := by
  constructor
  · intro hf g
    exact ⟨VP_in_VNP,complete_member_to_inclusion hc hf g⟩
  · intro h
    exact (h f).mpr hc.1

#print axioms VP_in_VNP
#print axioms complete_iff_equality

end Paper7.AlgebraicFamilies
