import Paper7.NativeRationalPair
import Paper7.NativeRationalApproximation

namespace Paper7.NativeRational

theorem pair_den (a b n:ℕ):(convergent a b n).den=(convPair a b n).2:=by
  rw [←pair_value]
  have h:=Rat.den_div_eq_of_coprime (a:=((convPair a b n).1:ℤ)) (b:=((convPair a b n).2:ℤ))
    (by exact_mod_cast pair_positive a b n) (by simpa only [Int.natAbs_natCast] using pair_coprime a b n)
  simp only [Int.cast_natCast] at h
  exact_mod_cast h

theorem pair_num (a b n:ℕ):(convergent a b n).num=((convPair a b n).1:ℤ):=by
  rw [←pair_value]
  have h:=Rat.num_div_eq_of_coprime (a:=((convPair a b n).1:ℤ)) (b:=((convPair a b n).2:ℤ))
    (by exact_mod_cast pair_positive a b n) (by simpa only [Int.natAbs_natCast] using pair_coprime a b n)
  simpa only [Int.cast_natCast] using h

def candidate (r m n:ℕ):ℤ×ℕ:=
  ((r:ℤ)*(convPair r m n).2-(m:ℤ)*(convPair r m n).1,(convPair r m n).2)

theorem candidate_exists (A m r P:ℕ) (large:2*A^2<m) (mb:m≤2^P) (a:ℤ) (b:ℕ)
    (valid:Valid A m r a b):
    ∃n≤2*(P+1),Valid A m r (candidate r m n).1 (candidate r m n).2 ∧
      ((candidate r m n).1:ℚ)/(candidate r m n).2=(a:ℚ)/b:=by
  obtain ⟨an,bp,bd,cong_⟩:=valid
  obtain ⟨j,n,nb,eq_,cv⟩:=convergent_exists A m r P large mb a b ⟨an,bp,bd,cong_⟩
  let x:=(convPair r m n).1
  let y:=(convPair r m n).2
  have yp:0<y:=pair_positive r m n
  have yl:y≤b:=by
    have h:=denominator_le j b bp
    rw [cv,pair_den] at h
    exact h
  have ratxy:(j:ℚ)/b=(x:ℚ)/y:=cv.trans (pair_value r m n).symm
  have cross:j*(y:ℤ)=(x:ℤ)*b:=by
    have h:=(div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt bp) (by exact_mod_cast Nat.ne_of_gt yp)).mp ratxy
    exact_mod_cast h
  have num:((r:ℤ)*y-(m:ℤ)*x)*b=a*y:=by nlinarith [eq_,cross]
  have height:((r:ℤ)*y-(m:ℤ)*x).natAbs≤a.natAbs:=by
    have h:=congrArg Int.natAbs num
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    have mul_:((r:ℤ)*y-(m:ℤ)*x).natAbs*b≤a.natAbs*b:=by
      rw [h]
      exact Nat.mul_le_mul_left _ yl
    exact Nat.le_of_mul_le_mul_right mul_ bp
  refine ⟨n,nb,?_,?_⟩
  · refine ⟨height.trans an,yp,yl.trans bd,?_⟩
    change (m:ℤ)∣(r:ℤ)*y-((r:ℤ)*y-(m:ℤ)*x)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  · change ((((r:ℤ)*y-(m:ℤ)*x:ℤ):ℚ)/(y:ℚ))=(a:ℚ)/b
    apply (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt yp) (by exact_mod_cast Nat.ne_of_gt bp)).mpr
    exact_mod_cast num

end Paper7.NativeRational
#print axioms Paper7.NativeRational.candidate_exists
