import Paper7.QuantumWireSegments
import Paper7.QuantumFiniteAbsorption

/-! The actual three given gates on |0> have irrational first-bit
probability, excluding all finite absorbing fair-coin transition tables. -/
namespace Paper7.QuantumHTH
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFiniteAbsorption
def gates:List Single:=[.H,.T,.H]
theorem numerator:matrix gates false false=⟨1,1,0,0⟩:=rfl
theorem count_:count gates=2:=rfl
theorem denominator:scale^2=2:=by unfold scale;exact_mod_cast root_sq
theorem amplitude:standard gates false false=value ⟨1,1,0,0⟩/2:=by
  rw [←standard_value,numerator,count_,denominator]
theorem probability:Complex.normSq (standard gates false false)=(2+Real.sqrt 2)/4:=by
  rw [amplitude,Complex.normSq_div,Complex.normSq_apply]
  norm_num [value];nlinarith [root_sq]
theorem irrational:Irrational (Complex.normSq (standard gates false false)):=by
  rw [probability]
  simpa using (irrational_sqrt_two.ratCast_add (2:ℚ)).div_ratCast (q:=4) (by norm_num)
theorem impossible [Fintype S] (m:Table S) (live:Live m) (p:S→ℝ)
    (first:∀s,2*p s=read p (m s false)+read p (m s true)+(bias m s:ℝ)) (s:S):
    p s≠Complex.normSq (standard gates false false):=by
  intro eq;obtain ⟨v,exact_⟩:=rational m live p first
  exact irrational ⟨v s,(exact_ s).symm.trans eq⟩
#print axioms probability
#print axioms impossible
end Paper7.QuantumHTH
