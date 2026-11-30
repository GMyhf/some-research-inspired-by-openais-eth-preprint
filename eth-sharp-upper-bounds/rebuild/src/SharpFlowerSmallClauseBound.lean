import T2ClauseCap

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open SharpETH.Fixed.CanonicalDispatch

/-- A uniform exponent cap for the original clause branch on every
exceptional input of fewer than 20 declared variables. This bounds the
same T1 execution; it does not construct a new fixed machine or assume
the number of physical rows is bounded. -/
def smallClauseExponent (k K : Nat) : ℝ :=
  (K : ℝ)*(8*(4*(k : ℝ)*((2^38 : Nat) : ℝ)+1)+3)*
      Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ)))*10

theorem small_clause_exponent_nonneg (k K : Nat) :
    0 ≤ smallClauseExponent k K := by
  unfold smallClauseExponent
  positivity

theorem clause_cap_small_exponent (k K : Nat) (i : Input) (hn : i.n < 20) :
    exponent k K i (clauseCap i) ≤ smallClauseExponent k K := by
  have hlog : 4 ≤ Real.logb 2 ((i.n : ℝ)+16) := by
    calc
      4 = Real.logb 2 16 := by
        rw [show (16:ℝ) = 2^4 by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [show (0:ℝ) ≤ (i.n:ℝ) by positivity])
  have denom : 2 ≤ Real.sqrt (Real.logb 2 ((i.n : ℝ)+16)) := by
    have h := Real.sqrt_le_sqrt hlog
    norm_num at h ⊢
    exact h
  have num : (i.n : ℝ) ≤ 20 := by
    exact_mod_cast (Nat.le_of_lt hn)
  have bound : (i.n : ℝ)/Real.sqrt (Real.logb 2 ((i.n : ℝ)+16)) ≤ 10 := by
    apply (div_le_iff₀ (show 0 < Real.sqrt (Real.logb 2 ((i.n : ℝ)+16)) by linarith)).2
    linarith
  rw [clauseCap,if_pos hn]
  unfold exponent smallClauseExponent
  exact mul_le_mul_of_nonneg_left bound (by positivity)


/-- The length bridge already proved for the physical source. Its constants
do not depend on the number of repetitions in the incoming clause list. -/
theorem dispatcher_source_bits (k : Nat) (i : Input) (wide : widthOK k i) :
    (src i).length+1 ≤ (8+12*k)*(i.n+i.rows.length+1)^2 :=
  src_length_sq k i wide

#print axioms small_clause_exponent_nonneg
#print axioms clause_cap_small_exponent
#print axioms dispatcher_source_bits
end SharpETH.Ordinary

