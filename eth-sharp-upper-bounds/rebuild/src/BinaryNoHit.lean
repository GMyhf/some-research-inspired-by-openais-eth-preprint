import Mathlib.Tactic

namespace ETHSharpOuter.Greedy

/-- First two nonnegative terms of the binomial expansion. -/
private theorem bernoulliNat (v u d : ℕ) :
    v^(d+1) + (d+1)*u*v^d ≤ (v+u)^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have a := Nat.mul_le_mul_left (v+u) ih
    have b : v^(d+2) + (d+2)*u*v^(d+1) ≤
      (v+u)*(v^(d+1)+(d+1)*u*v^d) := by
      rw [show d+2=d+1+1 by omega,pow_succ v (d+1)]
      have h : (v+u)*(v^(d+1)+(d+1)*u*v^d) =
        v^(d+1)*v + (d+1+1)*u*v^(d+1) + u*((d+1)*u*v^d) := by
        rw [pow_succ v d]
        ring
      rw [h]
      exact Nat.le_add_right _ _
    exact b.trans (by simpa [pow_succ (v+u) (d+1), Nat.mul_comm] using a)

/-- For lists of p indices, a support of size u at least m/p leaves at most
half of index lists missing the entire support. This statement is discrete
and avoids a rounding or probability-distribution convention. -/
theorem missing_lists_at_most_half (m u p : ℕ) (hu : u ≤ m)
    (hp : 0 < p) (large : m ≤ p*u) :
    2*(m-u)^p ≤ m^p := by
  let v := m-u
  have hmv : v+u=m := by dsimp [v]; omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have vbound : v ≤ (d+1)*u := (Nat.sub_le _ _).trans large
  have mul_ := Nat.mul_le_mul_right (v^d) vbound
  calc
    _ = v^(d+1) + v*v^d := by rw [pow_succ v d]; ring
    _ ≤ v^(d+1) + (d+1)*u*v^d := Nat.add_le_add_left mul_ _
    _ ≤ (v+u)^(d+1) := bernoulliNat v u d
    _ = _ := by rw [hmv]

#print axioms missing_lists_at_most_half
end ETHSharpOuter.Greedy

