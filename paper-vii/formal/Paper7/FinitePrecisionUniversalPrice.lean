import Paper7.FinitePrecisionUniversalGeneration

/-! Aggregate the actual candidate-number ripple cost over every stage.
Wire-offset arithmetic is also retrievable by a measured binary ripple,
using the declared gate-count bound as its only required headroom. -/

namespace Paper7.UniversalGenerator
open BitStream UniversalCodec
open scoped BigOperators

def allOpcodeColumns (s:ℕ) :=
  ∑i:Fin s,((UniversalRow.codes s i.val).map (fun g=>(tapeNumber s g).columns)).sum

theorem columns_bound (s:ℕ) : allOpcodeColumns s≤s*candidates s*(2*width s*width s+3*width s) := by
  calc
    _ ≤ ∑_i:Fin s,candidates s*(2*width s*width s+3*width s):=by
      apply Finset.sum_le_sum
      intro i _
      exact (all_columns s i.val).trans (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.pow_le_pow_left i.isLt.le 2) _))
    _ = _:=by simp [Nat.mul_assoc]

theorem old_offset (n m W:ℕ) (i:Fin n) (space:n+m≤2^W) :
    let r:=runRipple W (low W i.val []) (low W m []) false []
    readLow W r.tape=some ((IndexedInlining.old n m i).val,[]) ∧
    r.reads=2*W ∧ r.writes=W ∧ r.gates=5*W := by
  rw [indexed_add]
  have h:i.val+m<2^W:=(Nat.add_lt_add_right i.isLt m).trans_le space
  simp only [digit,Bool.false_eq_true,if_false,Nat.add_zero,low_inverse _ _ h]
  simp [IndexedInlining.old]

theorem bound_mono {n m w:ℕ} (h:n≤m) : circuitBound n w≤circuitBound m w := by
  have h1:=width_mono h;have h2:addressWidth (n+1)≤addressWidth (m+1):=width_mono (by omega)
  have prod:n*(6+w+2*addressWidth n)≤m*(6+w+2*addressWidth m):=Nat.mul_le_mul h (by omega)
  unfold circuitBound;omega

def outputLimit (s:ℕ) :=1+s*rowLimit s s+s*(4*width s+7)+4

theorem generated_file_size (s:ℕ) : (bitsFile s).length≤circuitBound (outputLimit s)
    (addressWidth ((s+1)*width s+s)) :=
  (indexed_file s).2.trans (bound_mono (UniversalOutput.cost s))

theorem generator (s:ℕ) :
    (BitStream.circuit ((address _).via (SerializedBox.universalNames s))).parse (bitsFile s)=
      some (UniversalOutput.verifier s,[]) ∧
    (generated s).2.1≤s*(candidates s+1) ∧
    (generated s).2.2.1=(generated s).2.1*width s ∧
    (generated s).2.2.2≤1+s*limit s+6*finalLimit s ∧
    allOpcodeColumns s≤s*candidates s*(2*width s*width s+3*width s) ∧
    (bitsFile s).length≤circuitBound (outputLimit s) (addressWidth ((s+1)*width s+s)) :=
  ⟨(indexed_file s).1,(generated_work s).1,(generated_work s).2.1,(generated_work s).2.2,
    columns_bound s,generated_file_size s⟩

#print axioms old_offset
#print axioms generator
end Paper7.UniversalGenerator
