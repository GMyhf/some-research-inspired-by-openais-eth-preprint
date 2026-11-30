import Paper7.NativeIntegerCRTCentered
import Mathlib.Data.Rat.Lemmas

namespace Paper7.NativeRational

def Valid (A m r:ℕ) (a:ℤ) (b:ℕ):Prop:=
  a.natAbs≤A ∧ 0<b ∧ b≤A ∧ (m:ℤ)∣(r:ℤ)*b-a

theorem unique (A m r:ℕ) (large:2*A^2<m) (a c:ℤ) (b d:ℕ)
    (ab:Valid A m r a b) (cd:Valid A m r c d):
    (a:ℚ)/(b:ℚ)=(c:ℚ)/(d:ℚ):=by
  obtain ⟨an,bp,bd,ac⟩:=ab
  obtain ⟨cn,dp,dd,cc⟩:=cd
  have divisible:(m:ℤ)∣a*d-c*b:=by
    have h':(m:ℤ)∣((r:ℤ)*d-c)*b-((r:ℤ)*b-a)*d:=
      dvd_sub (dvd_mul_of_dvd_left cc (b:ℤ)) (dvd_mul_of_dvd_left ac (d:ℤ))
    convert h' using 1
    ring
  have bound:(a*d-c*b).natAbs<m:=by
    have triangle:=Int.natAbs_sub_le (a*(d:ℤ)) (c*(b:ℤ))
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have left_:=Nat.mul_le_mul an dd
    have right_:=Nat.mul_le_mul cn bd
    nlinarith
  have cross:a*d=c*b:=sub_eq_zero.mp
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divisible (by simpa only [Int.natAbs_natCast] using bound))
  apply (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt bp) (by exact_mod_cast Nat.ne_of_gt dp)).mpr
  exact_mod_cast cross

theorem original_precision (B H:ℕ):2*(2^(B+H))^2<2^(2*(B+H)+3):=by
  rw [←pow_mul,pow_add]
  have positive:=Nat.two_pow_pos ((B+H)*2)
  rw [Nat.mul_comm 2 (B+H)]
  norm_num
  omega

end Paper7.NativeRational
#print axioms Paper7.NativeRational.unique
#print axioms Paper7.NativeRational.original_precision
