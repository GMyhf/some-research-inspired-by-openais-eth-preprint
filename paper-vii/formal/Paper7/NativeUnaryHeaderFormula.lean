import Paper7.CircuitLanguageResidueSlices
import Paper7.NativeUnaryHeaderBytes

/-! Test for the first genuine zero in a finite unary prefix. The test
reads the candidate byte and every preceding byte by actual Boolean
rows and needs no width advice. -/
namespace Paper7.NativeUnaryHeader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CircuitLanguages.Preparation.ResidueSlices

def every (n:Term k) (f:Formula (k+1)):Formula k:=.same false (.any n (.same false f))
theorem every_value (n:Term k) (f:Formula (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool):
    (every n f).value v m=true ↔ ∀j<n.eval v,f.value (extend v j) m=true:=by
  simp [every,Formula.same_value,Formula.any_value]
theorem every_safe (n:Term k) (f:Formula (k+1)) (v:Fin k→ℕ) (u:ℕ)
    (each:∀j<n.eval v,f.safe (extend v j) u):(every n f).safe v u:=by
  refine ⟨(Formula.any_safe ..).mpr (fun j hj=>⟨each j hj,trivial⟩),trivial⟩
def test (b:Term k):Formula k:=.binary (· && ·) (every b (.bit (index k))) (.same false (.bit b))
theorem tested (b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):(test b).value v m=true ↔ headed m (b.eval v):=by
  rw [test,Formula.binary_value,Bool.and_eq_true,every_value,Formula.same_value]
  simp only [UniformTableau.bit_value,index,Term.eval,extend,Fin.lastCases_last,decide_eq_true_eq];rfl
theorem safe (b:Term k) (v:Fin k→ℕ) (u:ℕ) (small:b.eval v<u):(test b).safe v u:=by
  refine ⟨every_safe b _ v u (fun j hj=>?_),⟨small,trivial⟩⟩
  change (index k).eval (extend v j)<u
  simpa only [index,Term.eval,extend,Fin.lastCases_last] using hj.trans small

end Paper7.NativeUnaryHeader
#print axioms Paper7.NativeUnaryHeader.tested
