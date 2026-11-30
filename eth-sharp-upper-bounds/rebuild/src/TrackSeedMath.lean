import TrackGenerator
namespace SharpETH.Compact.ActualTrack
open Paper7 Polynomial
open scoped Polynomial BigOperators

def pascal (p : Nat) : Nat → Nat → Coeff p
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | i+1, k+1 => pascal p i k + pascal p i (k+1)

theorem pascal_exact (p i k : Nat) : pascal p i k = (i.choose k : Coeff p) := by
  induction i generalizing k with
  | zero => cases k <;> simp [pascal]
  | succ i ih =>
    cases k with
    | zero => simp [pascal]
    | succ k => rw [pascal,ih,ih,Nat.choose_succ_succ,Nat.cast_add]

def binomialSigned (p : Nat) : Nat → Nat → Coeff p
  | 0, 0 => 1
  | 0, _+1 => 0
  | i+1, 0 => binomialSigned p i 0
  | i+1, k+1 => binomialSigned p i (k+1) - binomialSigned p i k

theorem signed_exact (p i k : Nat) :
    binomialSigned p i k = ((1-X : (Coeff p)[X])^i).coeff k := by
  induction i generalizing k with
  | zero => cases k <;> simp [binomialSigned,Polynomial.coeff_one]
  | succ i ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub]
    cases k with
    | zero =>
      rw [binomialSigned,ih,coeff_mul_X_zero,sub_zero]
    | succ k =>
      rw [binomialSigned,ih,ih,coeff_mul_X]

def inv (p d k : Nat) : Coeff p :=
  if k≤d then pascal p (d+k) k else 0

def seed (p d j : Nat) : Coeff p :=
  ∑ ab ∈ Finset.antidiagonal j, binomialSigned p (d+1) ab.1 * inv p d ab.2

theorem seed_exact (p d j : Nat) : seed p d j =
    ((MainParity.printed d).map (Int.castRingHom (Coeff p))).coeff j := by
  rw [TrackGenerator.printed_mod_explicit,coeff_mul]
  apply Finset.sum_congr rfl
  intro ab _
  rw [signed_exact]
  congr 1
  simp [inv,pascal_exact,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,Nat.lt_succ_iff]

#print axioms pascal_exact
#print axioms signed_exact
#print axioms seed_exact
end SharpETH.Compact.ActualTrack
