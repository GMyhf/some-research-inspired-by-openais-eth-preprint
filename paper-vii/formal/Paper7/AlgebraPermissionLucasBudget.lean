import Paper7.AlgebraPermissionLucasCoefficients

/-! A single symmetric working width suffices for the full integer
Lucas power product, its positive modulus, and all lower powers. -/
namespace Paper7.PermissionLucasBudget
open PermissionUniversalPath PermissionLucasCoefficients
def level (s d h:ℕ):=s+3*d*h+3*d+3

theorem abs_bounds (d:ℕ):(seq d).1.natAbs≤2^(3*d) ∧ (seq d).2.natAbs≤2^(3*d):=by
  obtain ⟨a,b⟩:=power_two_bound d
  constructor
  · apply Int.ofNat_le.mp;simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using a
  · apply Int.ofNat_le.mp;simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using b
theorem modulus_eq (d:ℕ) (positive:0<d):0<modulus d ∧ (seq d).1=(modulus d:ℤ):=by
  cases d with
  | zero=>omega
  | succ d=>
    have e:0<(seq (d+1)).1:=(show (0:ℤ)<5^d by positivity).trans_le (grows d).1
    have cast:((modulus (d+1)):ℤ)=(seq (d+1)).1:=by rw [modulus,Int.natCast_natAbs,abs_of_pos e]
    exact ⟨by exact_mod_cast (show 0<(modulus (d+1):ℤ) by rwa [cast]),cast.symm⟩

theorem modulus_fits (s d h:ℕ):modulus d<2^(level s d h+1):=
  (abs_bounds d).1.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold level;omega))
theorem product (s d h:ℕ) (y:ℤ) (fit:y.natAbs<2^s):
    (y*(-(seq d).2)^h).natAbs<2^(level s d h):=by
  have bv:(-(seq d).2).natAbs≤2^(3*d):=by rw [Int.natAbs_neg];exact (abs_bounds d).2
  have p:(-(seq d).2).natAbs^h≤2^(3*d*h):=by rw [pow_mul];exact Nat.pow_le_pow_left bv h
  rw [Int.natAbs_mul,Int.natAbs_pow]
  calc y.natAbs*(-(seq d).2).natAbs^h≤y.natAbs*2^(3*d*h):=Nat.mul_le_mul_left _ p
       _<2^s*2^(3*d*h):=Nat.mul_lt_mul_of_pos_right fit (Nat.two_pow_pos _)
       _=2^(s+3*d*h):=(pow_add ..).symm
       _≤2^(level s d h):=Nat.pow_le_pow_right (by decide) (by unfold level;omega)

theorem shifted (s k:ℕ) (y:ℤ) (fit:2*((2:ℤ)^k*y).natAbs<2^(s+1)):
    ((2:ℤ)^k*y).natAbs<2^s ∧ y.natAbs<2^s:=by
  rw [pow_succ] at fit
  have first_:((2:ℤ)^k*y).natAbs<2^s:=by omega
  have one:1≤(2:ℕ)^k:=Nat.two_pow_pos k
  have eq:((2:ℤ)^k*y).natAbs=2^k*y.natAbs:=by simp [Int.natAbs_mul,Int.natAbs_pow]
  exact ⟨first_,(Nat.le_mul_of_pos_left _ one).trans_lt (eq ▸ first_)⟩

#print axioms product
#print axioms shifted
end Paper7.PermissionLucasBudget
