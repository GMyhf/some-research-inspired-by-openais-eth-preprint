import Paper7.HomogeneousCompilation
import Paper7.CircuitDegree

/-! Exact homogeneous output, with no residual higher degrees. The target
degree is bounded by the actual original circuit, so the binary geometric
cost is absorbed by its size before coefficient convolution is charged. -/

namespace Paper7.ExactDivisionElimination

open SharedCircuit TreeDescent MvPolynomial
open HomogeneousCompilation DivisionElimination

variable {I : Type} {F : Type*} [Field F]

theorem exact_trace (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (a : I → F) (y : F) (ha : t.run a = some y) :
    ∃ c : Circuit F I Unit, c.gates ≤ (64*t.length+50)*(d+1)^2 ∧
      c.evalMap C X () = H := by
  by_cases hz : H=0
  · refine ⟨.wiring (fun _ => .inr 0),by simp [Circuit.gates],?_⟩
    simp [Circuit.evalMap,Wire.evalMap,hz]
  · have hd := CircuitDegree.target_degree (RationalCircuit.compile t.program).body
      ((RationalCircuit.compile t.program).numerator t.output)
      ((RationalCircuit.compile t.program).denominator t.output) H d hH hz
      (t.den_ne_zero a y ha) hformal
    have hsize := CircuitDegree.binary_size_bound _ d hd
    have hclear := RationalCircuit.cleared_cost t.program
    obtain ⟨Q,hQ,hout⟩ := realized_trace_component t H d hH hformal a y ha
    have hb : Q.length ≤ 32*t.length+25 := by omega
    refine ⟨extract d Q.body Q.port,?_,?_⟩
    · calc
        _ ≤ 2*Q.length*(d+1)^2 := extract_cost d Q.body Q.port
        _ ≤ 2*(32*t.length+25)*(d+1)^2 := by gcongr
        _ = _ := by ring
    · rw [extract_polynomial,hout]

theorem exact_infinite_field [Infinite F] (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ c : Circuit F I Unit, c.gates ≤ (64*t.length+50)*(d+1)^2 ∧
      c.evalMap C X () = H := by
  by_cases hz : H=0
  · refine ⟨.wiring (fun _ => .inr 0),by simp [Circuit.gates],?_⟩
    simp [Circuit.evalMap,Wire.evalMap,hz]
  · have hd := CircuitDegree.target_degree (RationalCircuit.compile t.program).body
      ((RationalCircuit.compile t.program).numerator t.output)
      ((RationalCircuit.compile t.program).denominator t.output) H d hH hz hden hformal
    have hsize := CircuitDegree.binary_size_bound _ d hd
    have hclear := RationalCircuit.cleared_cost t.program
    obtain ⟨Q,hQ,hout⟩ := infinite_field_component t H d hH hformal hden
    have hb : Q.length ≤ 32*t.length+25 := by omega
    refine ⟨extract d Q.body Q.port,?_,?_⟩
    · calc
        _ ≤ 2*Q.length*(d+1)^2 := extract_cost d Q.body Q.port
        _ ≤ 2*(32*t.length+25)*(d+1)^2 := by gcongr
        _ = _ := by ring
    · rw [extract_polynomial,hout]

#print axioms exact_trace
#print axioms exact_infinite_field

end Paper7.ExactDivisionElimination
