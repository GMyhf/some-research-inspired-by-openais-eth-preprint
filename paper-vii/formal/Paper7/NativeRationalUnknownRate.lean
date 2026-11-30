import Paper7.NativeRationalHeightCost
import Paper7.ReductionPolynomialOverhead

namespace Paper7.NativeRational

theorem unknown_exponent (M δ e:ℕ) (C:ℝ) (degree:δ≤2*M):
    (2:ℝ)^(e*δ)*(2:ℝ)^(C*CircuitBlocks.fee M δ)≤
      (2:ℝ)^((C+5*(e:ℝ))*CircuitBlocks.fee M δ):=by
  have bound:=mul_le_mul_of_nonneg_left (degree_rate M δ degree) (Nat.cast_nonneg e : (0:ℝ)≤e)
  rw [←Real.rpow_natCast (2:ℝ) (e*δ),←Real.rpow_add (by norm_num:(0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith

theorem unknown_time (A e M δ H N T:ℕ) (C:ℝ) (budget:M+H≤N) (degree:δ≤2*M):
    (A:ℝ)*(unknownHeight M δ H+N+1:ℕ)^e*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee M δ)≤
      ((A*4^e:ℕ):ℝ)*(N+1:ℕ)^e*(1+(T:ℝ))*(2:ℝ)^((C+5*(e:ℝ))*CircuitBlocks.fee M δ):=by
  have first:(A:ℝ)*(unknownHeight M δ H+N+1:ℕ)^e≤
      ((A*4^e:ℕ):ℝ)*(N+1:ℕ)^e*(2:ℝ)^(e*δ):=by
    exact_mod_cast unknown_polynomial A e M δ H N budget
  have rate:=unknown_exponent M δ e C degree
  calc
    _≤(((A*4^e:ℕ):ℝ)*(N+1:ℕ)^e*(2:ℝ)^(e*δ))*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee M δ):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first (by positivity)) (by positivity)
    _=(((A*4^e:ℕ):ℝ)*(N+1:ℕ)^e*(1+(T:ℝ)))*((2:ℝ)^(e*δ)*(2:ℝ)^(C*CircuitBlocks.fee M δ)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left rate (by positivity)

end Paper7.NativeRational
#print axioms Paper7.NativeRational.unknown_time
