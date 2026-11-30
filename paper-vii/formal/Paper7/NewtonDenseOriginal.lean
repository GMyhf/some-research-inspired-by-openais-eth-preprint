import Paper7.NewtonDenseCoefficients
import Paper7.NewtonDenseNumerator

/-! End-to-end P1 construction on a supplied finite table, including the
legal final public division, its actual arithmetic circuit, degree, and the
operation counts of the coefficient and difference passes. -/

namespace Paper7.DenseNewton

open Paper7.FinitePrecision Paper7.TreeDescent
open scoped BigOperators

def integerCoefficients (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) (k : Box n) : ℤ :=
  (entry (shape r n) (coefficients r n p a f).table ((address r n).symm k)).val

theorem transfer_value (r : ℕ) (n : Fin r → ℕ) (b : Box n → ℤ) (K : ℕ) (x : Box n) :
    (numerator r n b).evalMap (Int.castRingHom (Word K)) (fun i => (x i).val) () =
    ((MvPolynomial.eval (fun i => ((x i).val : ℤ)) (polynomial r n b) : ℤ) : Word K) := by
  rw [←numerator_polynomial, numerator_value, numerator_value]
  simp

theorem output_residue (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀ x, (lift x : Word p)=f x) (allowed : terminalPrice p lift ≤ a)
    (x : Box n) :
    (numerator r n (integerCoefficients r n p a f)).evalMap (Int.castRingHom (Word (a+p)))
      (fun i => (x i).val) () = ((2^a*lift x : ℤ) : Word (a+p)) := by
  let b := integerCoefficients r n p a f
  rw [transfer_value]
  simp only [polynomial, map_sum, map_mul, MvPolynomial.eval_C, eval_fallingPolynomial,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have cv (k : Box n) : (factorialWeight k : Word (a+p))*(b k : Word (a+p)) =
      ((2^a*mixedDifference lift k : ℤ) : Word (a+p)) := by
    simpa [b, integerCoefficients] using coefficients_correct r n p a f lift h allowed k
  change (∑ k : Box n, (b k : Word (a+p)) *
    (((∏ i, binomial (x i) (k i) : ℤ) : Word (a+p)) * (factorialWeight k : Word (a+p)))) = _
  calc
    _ = ∑ k : Box n, ((∏ i, binomial (x i) (k i) : ℤ) : Word (a+p)) *
        ((2^a*mixedDifference lift k : ℤ) : Word (a+p)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [←cv]
      ring
    _ = ((2^a * (∑ k : Box n, (∏ i, binomial (x i) (k i))*mixedDifference lift k) : ℤ) :
          Word (a+p)) := by
      simp only [Int.cast_mul, Int.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [mixed_reconstruction]; simp

theorem word_costs (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) :
    let out := coefficients r n p a f
    out.queries=(∏ i, n i) ∧ out.subtractions≤(∏ i, n i)*(∑ i, n i) ∧
      out.factorialProducts=(∑ i, n i) ∧
      out.stripTests≤((shape r n).map (fun j => j*j.size)).sum ∧
      out.coefficientOperations=(∏ i, n i)*(r+2+3*Nat.clog 2 (a+p)) := by
  let lift : Box n → ℤ := fun x => (f x).val
  have d := original_differences r n p f lift (by intro x; simp [lift])
  dsimp only [coefficients]
  refine ⟨d.1, d.2.1, (preparation_cost ..).1.trans (shape_size r n).2,
    (preparation_cost ..).2, ?_⟩
  rw [sample_operations _ _ (r+2+3*Nat.clog 2 (a+p)) _ , (shape_size r n).1]
  intro i
  simp [makeCoefficient, (factorAt_value ..).2, shape_length]

theorem original (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀ x, (lift x : Word p)=f x) (allowed : terminalPrice p lift ≤ a) :
    let b := integerCoefficients r n p a f
    let P := numerator r n b
    P.gates=2*(∑ i, n i)+(r+2)*(∏ i, n i) ∧
    (polynomial r n b).totalDegree ≤ ∑ i, (n i-1) ∧
    ∀ x : Box n, let w := P.evalMap (Int.castRingHom (Word (a+p))) (fun i => (x i).val) ()
      2^a ∣ w.val ∧ publicShift p a w = f x := by
  dsimp only
  refine ⟨numerator_gates .., polynomial_degree .., ?_⟩
  intro x
  rw [← h x]
  apply (wordShift_iff p a (lift x) _).mpr
  have out := output_residue r n p a f lift h allowed x
  rw [out]
  let z : ℤ := 2^a*lift x
  let v := (z : Word (a+p)).val
  have word_eq : ((v : ℤ) : Word (a+p)) = (z : Word (a+p)) := by simp [v]
  have val_eq := (ZMod.intCast_eq_intCast_iff _ _ (2^(a+p))).mp word_eq
  simpa only [v, z, Nat.cast_pow, Nat.cast_ofNat] using val_eq

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.output_residue
#print axioms Paper7.DenseNewton.word_costs
#print axioms Paper7.DenseNewton.original
