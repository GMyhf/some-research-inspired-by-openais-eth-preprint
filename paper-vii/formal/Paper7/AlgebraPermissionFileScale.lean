import Paper7.AlgebraPermissionFilePrice

/-! Real-log form of the ordinary and replicated indexed file bounds,
with an absolute constant on every physical order at least two. -/
namespace Paper7.PermissionFileScale
open PermissionFileBounds PermissionFilePrice PermissionIndexedFile HCPermissions PhysicalCells HCSwitch

theorem log_bound {N:ℕ}(large:2≤N):(logSize N:ℝ)≤4*Real.logb 2 N:=by
  let x:=Real.logb 2 ((N+2:ℕ):ℝ)
  have nn:(2:ℝ)≤N:=by exact_mod_cast large
  have two:(1:ℝ)<2:=by norm_num
  have p0:0≤x:=Real.logb_nonneg two (by push_cast;linarith)
  have h:=Nat.ceil_lt_add_one p0
  have eq:⌈x⌉₊=Nat.clog 2 (N+2):=Real.natCeil_logb_natCast 2 (N+2)
  rw [eq] at h
  have high:x≤1+Real.logb 2 N:=by
    calc x≤Real.logb 2 (2*(N:ℝ)):=Real.logb_le_logb_of_le two (by positivity) (by push_cast;linarith)
         _=_:=by rw [Real.logb_mul (by norm_num) (by linarith),Real.logb_self_eq_one two]
  have one:(1:ℝ)≤Real.logb 2 N:=(Real.logb_self_eq_one two).symm.le.trans (Real.logb_le_logb_of_le two (by norm_num) nn)
  unfold logSize;push_cast;linarith

theorem growth {N m d:ℕ}(large:2≤N)(bound:m≤3000000*(N+2)^2*logSize N^d):
    (m:ℝ)≤12000000*4^d*(N:ℝ)^2*(Real.logb 2 N)^d:=by
  have npos:(2:ℝ)≤N:=by exact_mod_cast large
  have b:(m:ℝ)≤3000000*((N:ℝ)+2)^2*(logSize N:ℝ)^d:=by exact_mod_cast bound
  have factor:(N:ℝ)+2≤2*N:=by linarith
  have p:(logSize N:ℝ)^d≤(4*Real.logb 2 N)^d:=pow_le_pow_left₀ (Nat.cast_nonneg _) (log_bound large) _
  calc
    (m:ℝ)≤3000000*((N:ℝ)+2)^2*(logSize N:ℝ)^d:=b
    _≤3000000*(2*(N:ℝ))^2*(4*Real.logb 2 N)^d:=mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) factor 2) (by norm_num)) p (by positivity) (by positivity)
    _=_:=by rw [mul_pow];ring

variable {N:ℕ}(root:Fin N)

theorem ordinary (large:2≤N)(seed:HCPermissions.P (K:=1) (loopless N)→Bool):
  ((file (PhysicalCells.F root seed)).length:ℝ)≤12000000*4^2*(N:ℝ)^2*(Real.logb 2 N)^2:=
  growth large (PermissionFilePrice.ordinary root large seed)

theorem replicated (large:2≤N)(seed:HCPermissions.P (K:=printedK N) (loopless N)→Bool):
  ((file (PhysicalCells.F root seed)).length:ℝ)≤12000000*4^3*(N:ℝ)^2*(Real.logb 2 N)^3:=
  growth large (PermissionFilePrice.replicated root large seed)

#print axioms ordinary
#print axioms replicated
end Paper7.PermissionFileScale
