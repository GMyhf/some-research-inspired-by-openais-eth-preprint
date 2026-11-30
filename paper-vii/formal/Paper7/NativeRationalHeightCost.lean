import Paper7.NativeRationalUnknownHeight
import Paper7.CircuitBlocksRate

namespace Paper7.NativeRational

theorem degree_rate (M δ:ℕ) (degree:δ≤2*M):
    (δ:ℝ)≤5*CircuitBlocks.fee M δ:=by
  by_cases mz:M=0
  · subst M
    have dz:δ=0:=by omega
    simp [dz,CircuitBlocks.fee]
  by_cases dz:δ=0
  · subst δ
    simpa only [Nat.cast_zero] using (mul_nonneg (by norm_num:(0:ℝ)≤5) (CircuitBlocks.fee_nonneg M 0))
  have dp:0<(δ:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero dz
  have bound:(δ:ℝ)≤2*(M:ℝ):=by exact_mod_cast degree
  let r:ℝ:=(M:ℝ)/δ
  have rp:(1/2:ℝ)≤r:=by apply (le_div_iff₀ dp).mpr;linarith
  have logpos:0<Real.logb 2 (2+r):=Real.logb_pos (by norm_num) (by linarith)
  have log2:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at h ⊢
    linarith
  have logcap:Real.logb 2 (2+r)≤2*(2+r):=by
    rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
    have h:=Real.log_le_sub_one_of_pos (show 0<2+r by linarith)
    nlinarith [mul_le_mul_of_nonneg_left log2 (show 0≤2*(2+r) by linarith)]
  have root:Real.sqrt (Real.logb 2 (2+r))≤5*r:=by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg (r-1/2)]
  have product:(δ:ℝ)*Real.sqrt (Real.logb 2 (2+r))≤5*(M:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left root dp.le
    have ratio:(δ:ℝ)*r=(M:ℝ):=mul_div_cancel₀ _ dp.ne'
    nlinarith only [h,ratio]
  rw [CircuitBlocks.fee,if_neg mz]
  change (δ:ℝ)≤5*((M:ℝ)/Real.sqrt (Real.logb 2 (2+r)))
  rw [←mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr logpos)]
  exact product

theorem unknown_height_size (M δ H N:ℕ) (budget:M+H≤N):
    unknownHeight M δ H+N+1≤2^(δ+2)*(N+1):=by
  have power:1≤2^δ:=Nat.one_le_pow δ 2 (by decide)
  have hp:H≤N:=by omega
  have part:2^δ*H≤2^δ*N:=Nat.mul_le_mul_left _ hp
  unfold unknownHeight
  rw [pow_add]
  norm_num
  nlinarith

theorem unknown_polynomial (A e M δ H N:ℕ) (budget:M+H≤N):
    A*(unknownHeight M δ H+N+1)^e≤(A*4^e)*(N+1)^e*2^(e*δ):=by
  have h:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (unknown_height_size M δ H N budget) e)
  calc
    _≤A*(2^(δ+2)*(N+1))^e:=h
    _=(A*4^e)*(N+1)^e*2^(e*δ):=by
      rw [mul_pow,←pow_mul,Nat.add_mul,pow_add,Nat.mul_comm δ e]
      have four:(2:ℕ)^(2*e)=4^e:=by rw [pow_mul];rfl
      rw [four]
      ring

end Paper7.NativeRational
#print axioms Paper7.NativeRational.degree_rate
#print axioms Paper7.NativeRational.unknown_polynomial
