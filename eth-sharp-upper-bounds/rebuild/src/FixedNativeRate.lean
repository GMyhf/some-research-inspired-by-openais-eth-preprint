import Paper7.CircuitBlocksSparseCSPRate

noncomputable section
namespace SharpETH.Fixed
open Paper7.CircuitBlocks

/-- Sharp exponent normalization for the actual split-and-pad edge and
degree budgets. Zero edge instances are allowed and independently trivial. -/
theorem fee_for_fixed_layout {n m E d k : ℕ} (D : ℝ) (hD : 0 ≤ D)
    (sparse : (m : ℝ) ≤ D*n) (edges : E ≤ 4*k*m+n)
    (degree : d ≤ max k 3) (live : E = 0 ∨ 0 < d) :
    fee E d ≤ (8*(4*(k : ℝ)*D+1)+3)*SparseCSP.rate n (max 1 (k : ℝ)) := by
  obtain zero | positive := live
  · rw [zero, fee, if_pos rfl]
    unfold SparseCSP.rate
    positivity
  · have c0 : 0 ≤ 4*(k : ℝ)*D+1 := by positivity
    apply SparseCSP.normalized (4*(k : ℝ)*D+1) c0 positive ?_ degree
    have e : (E : ℝ) ≤ 4*(k : ℝ)*m+n := by exact_mod_cast edges
    have t := mul_le_mul_of_nonneg_left sparse (by positivity : 0 ≤ 4*(k : ℝ))
    have cap : (E : ℝ) ≤ (4*(k : ℝ)*D+1)*n := by nlinarith only [e,t]
    exact cap.trans (by nlinarith only [mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) n)])

#print axioms fee_for_fixed_layout
end SharpETH.Fixed
