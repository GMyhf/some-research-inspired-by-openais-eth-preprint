import Paper7.ReesCircuit
import Paper7.CircuitBasechange

set_option maxHeartbeats 1600000

namespace Paper7.MarkerExtension

open TreeDescent FiniteArithmetic MvPolynomial BalancedFactors EuclideanCuts
open scoped Classical

variable {I J K L : Type} [Fintype I] [Field K] [Field L]

omit [Fintype I] in
theorem marked_map (f : K →+* L) (c : Circuit K (I⊕J) Unit) :
    ReesCircuit.marked (circuitMap f c)=map (map f) (ReesCircuit.marked c) := by
  let q : MvPolynomial I (MvPolynomial J K) →+* MvPolynomial I (MvPolynomial J L) := map (map f)
  have hh := BooleanSelectors.map_eval q (C.comp C) c
    (Sum.elim X (fun j : J => C (X j))) ()
  have hf : q.comp (C.comp (C : K →+* MvPolynomial J K))=
      (C.comp C).comp f := by ext a; simp [q]
  have hx : q ∘ Sum.elim X (fun j : J => C (X j))=
      (Sum.elim X (fun j : J => (C (X j) : MvPolynomial I (MvPolynomial J L)))) := by
    funext a
    cases a <;> simp [q]
  rw [hf,hx] at hh
  exact (CircuitBasechange.circuit f (C.comp C) c _ ()).trans hh.symm

omit [Fintype I] in
theorem degree_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (P : MvPolynomial I A) (i : I) : (map f P).degreeOf i≤P.degreeOf i := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf i (support_map_subset f P hd)

theorem corner [Infinite L] (f : K →+* L) (c : Circuit K (I⊕J) Unit)
    (k d : ℕ) (h : ∀ i,(ReesCircuit.marked c).degreeOf i≤k) :
    Border (binaryOutputs J L d (c.gates+1))
      (coefficients d (map f (coeff (BoxTop.exponent k) (ReesCircuit.marked c)))) := by
  have hd (i : I) : (ReesCircuit.marked (circuitMap f c)).degreeOf i≤k := by
    rw [marked_map]
    exact (degree_map _ _ i).trans (h i)
  have hh := ReesCircuit.corner_border (circuitMap f c) k d hd
  simpa only [circuitMap_cost,marked_map,coeff_map] using hh

#print axioms marked_map
#print axioms corner

end Paper7.MarkerExtension
