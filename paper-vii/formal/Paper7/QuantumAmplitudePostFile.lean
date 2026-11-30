import Paper7.QuantumTensorHeight
import Paper7.NativePolynomialRadixPost

/-! On the actual signed integer contraction at the selected power of
two, the ordinary decoder returns exactly the four coordinate words of
the original circuit numerator. The modulus and precision are explicit. -/
noncomputable section
namespace Paper7.QuantumPolynomial
open Polynomial QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork NativeIntegerPolynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial
def vertices (gs:List (Gate n)) (x y:Basis n):=(list_ gs x y).length
def radius (gs:List (Gate n)) (x y:Basis n):=digitBound (4*stages gs) (vertices gs x y) 4 (fun _=>gs.length+1)
def lengthT (gs:List (Gate n)) (x y:Basis n):=vertices gs x y*3+1
def wbits (gs:List (Gate n)) (x y:Basis n):=NativeMonicHorner.precision (radius gs x y) 0 (lengthT gs x y)
def integer (gs:List (Gate n)) (x y:Basis n):=(poly gs x y).eval ((2:ℤ)^(radius gs x y+1))
def postSource (gs:List (Gate n)) (x y:Basis n):=NativePolynomialPost.source (radius gs x y) (wbits gs x y)
  (lengthT gs x y) 3 (lengthT gs x y*(radius gs x y+1)) monic (integer gs x y)
theorem coefficients_:PermissionCompanionPolynomial.coeffs (n:=3) (X^4+1:ℤ[X])=monic:=by
  funext i;fin_cases i <;>simp [PermissionCompanionPolynomial.coeffs,monic,coeff_X_pow,coeff_one]
theorem real_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun L=>C*(L+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x y:Basis n),Fields.bits (f (postSource gs x y))=
      NativeMonicHorner.coefficients (wbits gs x y) 3 (coords (QuantumMarginal.numerator gs x y)):=by
  obtain ⟨D,o,f,C,e,cost,all_⟩:=formal_postprocessor
  refine ⟨D,o,f,C,e,cost,?_⟩;intro n gs x y
  have call:=all_ (4*stages gs) (vertices gs x y) 3 0 (entries gs x y) (fun _=>gs.length+1) (X^4+1) (locals gs x y)
  dsimp only at call;rw [coefficients_] at call
  have degree:(poly gs x y).natDegree<lengthT gs x y:=by
    have d:=degree_bound (entries gs x y)
    exact Nat.lt_succ_of_le d
  change Fields.bits (f (postSource gs x y))=NativeMonicHorner.resultFile (wbits gs x y) 3 (lengthT gs x y) monic (poly gs x y).coeff at call
  rw [call,NativeMonicHorner.resultFile,recovered gs x y _ degree]
#print axioms real_file
end Paper7.QuantumPolynomial
end
