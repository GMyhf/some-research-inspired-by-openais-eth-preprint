import Paper7.NativeRationalConvergents

namespace Paper7.NativeRational

theorem denominator_le (j:ℤ) (b:ℕ) (positive:0<b):((j:ℚ)/(b:ℚ)).den≤b:=by
  have nz:(b:ℤ)≠0:=by exact_mod_cast Nat.ne_of_gt positive
  rw [show (b:ℚ)=((b:ℤ):ℚ) by simp,←Rat.divInt_eq_div,Rat.den_divInt,if_neg nz,Int.natAbs_natCast]
  exact Nat.div_le_self _ _

theorem approximation (A m r:ℕ) (large:2*A^2<m) (a j:ℤ) (b:ℕ)
    (an:a.natAbs≤A) (bp:0<b) (bd:b≤A) (eq_:(r:ℤ)*b-a=(m:ℤ)*j):
    |(r:ℝ)/m-((j:ℚ)/b:ℚ)|<1/(2*((j:ℚ)/b:ℚ).den^2):=by
  have mp:0<m:=by omega
  have mr:(0:ℝ)<m:=by exact_mod_cast mp
  have br:(0:ℝ)<b:=by exact_mod_cast bp
  have num:2*a.natAbs*b<m:=by
    have h:=Nat.mul_le_mul an bd
    nlinarith
  have nr:(2:ℝ)*|(a:ℝ)| *b<(m:ℝ):=by
    rw [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast num
  have cross:(r:ℝ)*b-a=(m:ℝ)*j:=by exact_mod_cast eq_
  have diff:(r:ℝ)/m-(j:ℝ)/b=(a:ℝ)/((m:ℝ)*b):=by
    field_simp
    nlinarith
  simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  rw [diff,abs_div,abs_mul,abs_of_pos mr,abs_of_pos br]
  have first_:|(a:ℝ)|/((m:ℝ)*b)<1/(2*(b:ℝ)^2):=by
    apply (div_lt_div_iff₀ (mul_pos mr br) (by positivity)).mpr
    nlinarith
  have denle:(((j:ℚ)/b:ℚ).den:ℝ)≤b:=by exact_mod_cast denominator_le j b bp
  have dp:(0:ℝ)<((j:ℚ)/b:ℚ).den:=by exact_mod_cast ((j:ℚ)/b:ℚ).pos
  apply first_.trans_le
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem convergent_exists (A m r P:ℕ) (large:2*A^2<m) (mb:m≤2^P) (a:ℤ) (b:ℕ)
    (valid:Valid A m r a b):
    ∃j:ℤ,∃n≤2*(P+1),(r:ℤ)*b-a=(m:ℤ)*j ∧ (j:ℚ)/b=convergent r m n:=by
  obtain ⟨an,bp,bd,j,eq_⟩:=valid
  have close:=approximation A m r large a j b an bp bd eq_
  have exists_:=Real.exists_rat_eq_convergent close
  have small:m<2^(P+1):=by
    rw [pow_succ]
    have positive:=Nat.two_pow_pos P
    omega
  obtain ⟨n,bound,value⟩:=bounded_convergents (P+1) r m small ((j:ℚ)/b) exists_
  exact ⟨j,n,bound,eq_,value⟩

end Paper7.NativeRational
#print axioms Paper7.NativeRational.convergent_exists
