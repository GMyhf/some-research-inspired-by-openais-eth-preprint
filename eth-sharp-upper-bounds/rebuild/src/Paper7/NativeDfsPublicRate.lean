import Paper7.NativeDfsGeometricRate
/-! The fixed polynomial in the public schedule incurs a summable
exponent over active levels even when the maximum degree grows. The
integer floor of the log ratio is compared to the original real fee. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate

theorem public_log {s l j C:ℕ} (sp:0<s) (lp:0<l) (ls:l≤s.log2) (down:(2^j)^3<C*l.sqrt):
    (s.log2+1:ℝ)≤27*C*share s l j:=by
  let k:=s.log2
  have dj:2^j≤(2^j)^3:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide:1≤3)
  have jsmall:2^j≤C*(k+1):=dj.trans (down.le.trans (Nat.mul_le_mul_left _ ((Nat.sqrt_le_self l).trans (ls.trans (Nat.le_succ k)))))
  have rat:(k+1)^3≤27*s:=(absorbs 3 k (by decide)).trans (Nat.mul_le_mul_left 27 (Nat.log2_self_le sp.ne'))
  have rs:Real.sqrt l≤(k:ℝ)+1:=by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have kle:(l:ℝ)≤k:=by exact_mod_cast ls
    nlinarith [sq_nonneg (k:ℝ),show (0:ℝ)≤k by positivity]
  have ds:(2:ℝ)^j≤C*((k:ℝ)+1):=by exact_mod_cast jsmall
  have val:((k:ℝ)+1)^3≤27*s:=by exact_mod_cast rat
  have sp':0<Real.sqrt l:=Real.sqrt_pos.mpr (by exact_mod_cast lp)
  change (k:ℝ)+1≤(27*(C:ℝ))*((s:ℝ)/(Real.sqrt l*(2:ℝ)^j))
  rw [←mul_div_assoc,le_div_iff₀ (mul_pos sp' (by positivity))]
  have q:=mul_le_mul rs ds (by positivity) (by positivity)
  have t:=mul_le_mul_of_nonneg_left q (show 0≤(k:ℝ)+1 by positivity)
  nlinarith only [t,mul_le_mul_of_nonneg_left val (Nat.cast_nonneg C)]

theorem public_power {s l j C:ℕ} (sp:0<s) (lp:0<l) (ls:l≤s.log2) (down:(2^j)^3<C*l.sqrt)
    (A e:ℕ):((A*(s+1)^e:ℕ):ℝ)≤(2:ℝ)^((27*C*(A+e):ℕ)*share s l j):=by
  have hp:s+1≤2^(s.log2+1):=Nat.lt_log2_self
  have a:A≤2^A:=Nat.lt_two_pow_self.le
  have nat_:A*(s+1)^e≤2^((A+e)*(s.log2+1)):=by
    calc _≤2^A*(2^(s.log2+1))^e:=Nat.mul_le_mul a (Nat.pow_le_pow_left hp _)
         _=(2:ℕ)^(A+(s.log2+1)*e):=by rw [←pow_mul,←pow_add]
         _≤_:=Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le (A*s.log2)])
  have real_:((A*(s+1)^e:ℕ):ℝ)≤(2:ℝ)^((A+e)*(s.log2+1)):=by exact_mod_cast nat_
  apply real_.trans;rw [←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left (public_log sp lp ls down) (show 0≤(A:ℝ)+e by positivity)]

theorem floor_log (s δ:ℕ) (pos:0<δ):Real.logb 2 (2+(s:ℝ)/δ)≤((s/δ).log2:ℝ)+2:=by
  let l:=(s/δ).log2
  have rem:=Nat.mod_lt s pos
  have eqn:=Nat.mod_add_div s δ
  have near:s<(s/δ+1)*δ:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (s/δ)];omega
  have den:0<(δ:ℝ):=by exact_mod_cast pos
  have below:(s:ℝ)/δ<((s/δ:ℕ):ℝ)+1:=by rw [div_lt_iff₀ den];exact_mod_cast near
  have p:(((s/δ:ℕ):ℝ)+1)≤(2:ℝ)^(l+1):=by exact_mod_cast (Nat.lt_log2_self (n:=s/δ))
  have span:2+(s:ℝ)/δ≤(2:ℝ)^(l+2):=by
    rw [show l+2=(l+1)+1 by omega,pow_succ]
    have low:2≤(2:ℝ)^(l+1):=by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (Nat.le_add_left 1 l)
    linarith
  have h:=Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity) span
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num:1<(2:ℝ)),mul_one,Nat.cast_add,Nat.cast_ofNat] using h

theorem root_fee {s δ:ℕ} (sp:0<s) (dp:0<δ) (lp:0<(s/δ).log2):
    share s (s/δ).log2 0≤2*CircuitBlocks.fee s δ:=by
  let l:=(s/δ).log2;let D:=Real.logb 2 (2+(s:ℝ)/δ)
  have ratio:0≤(s:ℝ)/δ:=by positivity
  have den:0<D:=Real.logb_pos (by norm_num) (by linarith)
  have p:1≤(l:ℝ):=by exact_mod_cast lp
  have window:D≤4*(l:ℝ):=by linarith [floor_log s δ dp]
  have r:Real.sqrt D≤2*Real.sqrt l:=by apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩;rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg l)];linarith
  rw [share,pow_zero,mul_one,CircuitBlocks.fee,if_neg sp.ne',←mul_div_assoc,div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast lp)) (Real.sqrt_pos.mpr den)]
  nlinarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg s)]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.public_power
#print axioms Paper7.NativeDfsActive.Rate.root_fee
