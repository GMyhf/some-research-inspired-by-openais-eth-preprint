import Paper7.FinitePrecisionCorrelatedDegree
import Paper7.AlgebraNativeRowPoles

/-! Finite denominator clearing supplies the precise continuity statement
needed to extend integer-valued Newton formulas to every odd-denominator
rational input. No analytic completion or density axiom is assumed. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision

variable {I : Type}

theorem clear_polynomial (P : MvPolynomial I ℚ) :
    ∃a : ℕ,∃Q : MvPolynomial I Base,Q.map rationalMap=C ((2:ℚ)^a)*P := by
  induction P using MvPolynomial.induction_on with
  | C c=>
    obtain ⟨u,hu⟩ := NativeRow.pole_clears c
    refine ⟨NativeRow.pole c,C u,?_⟩
    simp only [map_C,hu,map_mul]
  | add P R hP hR=>
    obtain ⟨a,Q,hQ⟩ := hP
    obtain ⟨b,T,hT⟩ := hR
    refine ⟨a+b,C ((2:Base)^b)*Q+C ((2:Base)^a)*T,?_⟩
    simp only [map_add,map_mul,map_pow,map_ofNat,hQ,hT,pow_add]
    ring
  | mul_X P i hP=>
    obtain ⟨a,Q,hQ⟩ := hP
    refine ⟨a,Q*X i,?_⟩
    simp only [map_mul,map_X,hQ,mul_assoc]

theorem rational_close (P : MvPolynomial I ℚ) :
    ∃a : ℕ,∀q (x y : I→Base),
      (∀i,reduce (q+a) (x i)=reduce (q+a) (y i))→
      ∃u : Base,eval (fun i=>rationalMap (x i)) P-eval (fun i=>rationalMap (y i)) P=
        rationalMap ((2:Base)^q*u) := by
  obtain ⟨a,Q,hQ⟩ := clear_polynomial P
  refine ⟨a,fun q x y hxy=>?_⟩
  have he : reduce (q+a) (eval x Q)=reduce (q+a) (eval y Q) := by
    rw [mapped_eval,mapped_eval]
    exact congrArg (fun z : I→FinitePrecision.Word (q+a)=>eval z (Q.map (reduce (q+a)))) (funext hxy)
  have hd : (2:Base)^(q+a)∣eval x Q-eval y Q :=
    (reduce_zero_iff _ _).mp (by rw [map_sub,he,sub_self])
  obtain ⟨u,hu⟩ := hd
  have ec (z : I→Base) : rationalMap (eval z Q)=
      (2:ℚ)^a*eval (fun i=>rationalMap (z i)) P := by
    rw [mapped_eval,hQ,map_mul,eval_C]
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ (show (2:ℚ)^a≠0 by positivity)
  rw [mul_sub,←ec x,←ec y,←map_sub,hu,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat,pow_add]
  ring

#print axioms clear_polynomial
#print axioms rational_close

end Paper7.CorrelatedDegree
