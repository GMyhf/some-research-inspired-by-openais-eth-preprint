import Paper7.ReesBox
import Paper7.BorderCurve
import Paper7.BinaryCircuit
import Paper7.BooleanSelectors

namespace Paper7.ReesCircuit

open MvPolynomial TreeDescent HomogeneousCompilation BalancedFactors EuclideanCuts
open scoped BigOperators Classical

variable {I J K : Type} [Fintype I] [Field K]

noncomputable def marked (c : Circuit K (I⊕J) Unit) : MvPolynomial I (MvPolynomial J K) :=
  c.evalMap (C.comp C) (Sum.elim X (fun j => C (X j))) ()

noncomputable def specialize (c : Circuit K (I⊕J) Unit) (k : ℕ) (t : K) : Circuit K J Unit :=
  .seq (.seq (.wiring (fun a : I⊕J => a.elim (fun _ => .inr t⁻¹) (fun j => .inl j))) c)
    (.gate .mul (.inr (t^(Fintype.card I*k))) (.inl ()))

theorem cost (c : Circuit K (I⊕J) Unit) (k : ℕ) (t : K) :
    (specialize c k t).gates=c.gates+1 := by simp [specialize,Circuit.gates]

omit [Fintype I] in
theorem marker_value (c : Circuit K (I⊕J) Unit) (y : I → MvPolynomial J K) :
    eval y (marked c)=c.evalMap C (Sum.elim y X) () := by
  have hh := BooleanSelectors.map_eval (eval y) (C.comp C) c
    (Sum.elim X (fun j : J => C (X j))) ()
  have hf : (eval y).comp (C.comp (C : K →+* MvPolynomial J K))=C := by
    ext a
    simp
  have hx : (eval y) ∘ Sum.elim X (fun j : J => C (X j))=Sum.elim y X := by
    funext a
    cases a <;> simp
  simpa only [marked,hf,hx] using hh

theorem value (c : Circuit K (I⊕J) Unit) (k : ℕ) (t : K) :
    (specialize c k t).evalMap C X ()=
      C (t^(Fintype.card I*k))*eval (fun _ => C t⁻¹) (marked c) := by
  rw [marker_value]
  simp only [specialize,Circuit.evalMap,Wire.evalMap,Op.eval,Sum.elim_inr,Sum.elim_inl]
  congr 1
  congr 1
  funext a
  cases a <;> rfl

noncomputable def curve (P : MvPolynomial I (MvPolynomial J K)) (k : ℕ) (d : J →₀ ℕ) : Polynomial K :=
  ∑ m∈P.support,Polynomial.C (coeff d (coeff m P))*Polynomial.X^(Fintype.card I*k-m.degree)

theorem curve_value (P : MvPolynomial I (MvPolynomial J K)) (k : ℕ) (d : J →₀ ℕ) (t : K) :
    (curve P k d).eval t=coeff d ((ReesBox.reverse P k).eval (C t)) := by
  simp only [curve,ReesBox.reverse,Polynomial.eval_finset_sum,coeff_sum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,← map_pow]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm (coeff m P),coeff_C_mul]
  ring

theorem zero (P : MvPolynomial I (MvPolynomial J K)) (k : ℕ)
    (hp : ∀ i,P.degreeOf i≤k) (d : J →₀ ℕ) :
    (curve P k d).eval 0=coeff d (coeff (BoxTop.exponent k) P) := by
  rw [curve_value,map_zero,ReesBox.at_zero P k hp]

theorem nonzero (c : Circuit K (I⊕J) Unit) (k : ℕ)
    (hp : ∀ i,(marked c).degreeOf i≤k) (d : J →₀ ℕ) (t : K) (ht : t≠0) :
    (curve (marked c) k d).eval t=coeff d ((specialize c k t).evalMap C X ()) := by
  let u : (MvPolynomial J K)ˣ := Units.map C.toMonoidHom (Units.mk0 t ht)
  have hu : (u:MvPolynomial J K)=C t := rfl
  have hi : ((u⁻¹:(MvPolynomial J K)ˣ):MvPolynomial J K)=C t⁻¹ := by
    simp [u]
  rw [curve_value,← hu,ReesBox.at_unit _ k hp u,hu,hi,← map_pow,value]

theorem corner_border [Infinite K] (c : Circuit K (I⊕J) Unit) (k d : ℕ)
    (hp : ∀ i,(marked c).degreeOf i≤k) :
    Border (binaryOutputs J K d (c.gates+1))
      (coefficients d (coeff (BoxTop.exponent k) (marked c))) := by
  have h := BorderCurve.specialize (binaryOutputs J K d (c.gates+1))
    (fun e : Exponents J d => curve (marked c) k e.val) ?_
  · simpa only [zero _ k hp,coefficients] using h
  · intro t ht
    have hx (j : J) : (X j : MvPolynomial J K).totalDegree≤1 := by simp
    have hh := BinaryCircuit.output (specialize c k t) X hx () d
    rw [cost] at hh
    have he : (fun e : Exponents J d => (curve (marked c) k e.val).eval t)=
        coefficients d ((specialize c k t).evalMap C X ()) := by
      funext e
      exact nonzero c k hp e.val t ht
    rwa [he]

#print axioms cost
#print axioms marker_value
#print axioms curve_value
#print axioms zero
#print axioms nonzero
#print axioms corner_border

end Paper7.ReesCircuit
