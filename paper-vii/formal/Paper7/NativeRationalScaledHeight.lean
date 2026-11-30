import Paper7.NativeRationalUnique

namespace Paper7.NativeRational

theorem rat_mul_height (x y:ℚ):
    (x*y).num.natAbs≤x.num.natAbs*y.num.natAbs ∧ (x*y).den≤x.den*y.den:=by
  let g:=(x.num.natAbs*y.num.natAbs).gcd (x.den*y.den)
  have gp:0<g:=Nat.gcd_pos_of_pos_right _ (Nat.mul_pos x.den_pos y.den_pos)
  have den:x.den*y.den=(x*y).den*g:=by simpa only [Int.natAbs_mul] using Rat.den_mul_den_eq_den_mul_gcd x y
  have num:=congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd x y)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at num
  change x.num.natAbs*y.num.natAbs=(x*y).num.natAbs*g at num
  constructor
  · rw [num]
    exact Nat.le_mul_of_pos_right _ gp
  · rw [den]
    exact Nat.le_mul_of_pos_right _ gp

theorem scaled_height (B H:ℕ) (z:ℚ) (nb:z.num.natAbs≤2^B) (db:z.den≤2^B):
    (((2^H:ℕ):ℚ)*z).num.natAbs≤2^(B+H) ∧ (((2^H:ℕ):ℚ)*z).den≤2^(B+H):=by
  have h:=rat_mul_height ((2^H:ℕ):ℚ) z
  simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,Nat.one_mul] at h
  constructor
  · calc
      _≤2^H*z.num.natAbs:=h.1
      _≤2^H*2^B:=Nat.mul_le_mul_left _ nb
      _=2^(B+H):=by rw [pow_add,Nat.mul_comm]
  · exact h.2.trans (db.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end Paper7.NativeRational
#print axioms Paper7.NativeRational.scaled_height
