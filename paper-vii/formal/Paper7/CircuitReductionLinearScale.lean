import Paper7.CircuitReductionPaddingSource

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
open Filter Asymptotics

theorem growth (A:ℕ):Tendsto (size A) atTop atTop:=by
  apply tendsto_atTop.mpr;intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans ((Nat.le_succ n).trans (envelope_size A n))

theorem scaled (A:ℕ) (f:ℕ→ℕ) (small:Sublinear f):Sublinear (f∘size A):=by
  have limit:=small.comp_tendsto (growth A)
  have linear:(fun n:ℕ=>(size A n:ℝ))=O[atTop](fun n:ℕ=>(n:ℝ)):=by
    apply IsBigO.of_bound (2*((A:ℝ)+2))
    filter_upwards [eventually_ge_atTop 1] with n big
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg n)]
    have pos:(1:ℝ)≤n:=by exact_mod_cast big
    unfold size;push_cast;have aa:=Nat.cast_nonneg (α:=ℝ) A
    nlinarith [mul_nonneg (show 0≤(A:ℝ)+2 by linarith) (show 0≤(n:ℝ)-1 by linarith)]
  exact limit.trans_isBigO linear

theorem large_file (A K d N:ℕ):K*(N+1)^d≤(size A N)^(K+d):=by
  let w:=size A N
  have room:N+1≤w:=envelope_size ..
  have pos:1≤N+1:=by omega
  have hd:2≤w:=by
    have e:2*(N+1)≤w:=Nat.mul_le_mul_right (N+1) (show 2≤A+2 by omega)
    omega
  have coeff:K≤w^K:=(show K<2^K from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hd K)
  rw [pow_add];exact Nat.mul_le_mul coeff (Nat.pow_le_pow_left room d)

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding.scaled

