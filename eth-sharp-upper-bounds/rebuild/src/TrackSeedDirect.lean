import TrackSeedMath

namespace SharpETH.Compact.ActualTrack
open Paper7 Polynomial
open scoped Polynomial BigOperators

theorem signed_choose (p i k : Nat) :
    binomialSigned p i k = (-1:Coeff p)^k*(i.choose k : Coeff p) := by
  induction i generalizing k with
  | zero => cases k <;> simp [binomialSigned]
  | succ i ih =>
    cases k with
    | zero => simp [binomialSigned,ih]
    | succ k =>
      rw [binomialSigned,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem seed_sum (p d k : Nat) :
    seed p d k = ∑ i ∈ Finset.range (k+1),
      ((-1:Coeff p)^i*((d+1).choose i : Coeff p)) *
        (if k-i≤d then ((d+(k-i)).choose (k-i) : Coeff p) else 0) := by
  unfold seed
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [signed_choose]
  simp only [inv,pascal_exact]

#print axioms signed_choose
#print axioms seed_sum
end SharpETH.Compact.ActualTrack
