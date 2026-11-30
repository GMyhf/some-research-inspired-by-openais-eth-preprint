import Paper7.NewtonDenseBitBill

/-! The larger pointer field covers the materialized table slots, the emitted
arithmetic wires and their bit payloads. The mixed-radix values themselves
use the narrower original data/index word. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision Paper7.TreeDescent NativeBinary
open scoped BigOperators

theorem table_extent (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (K : ℕ) :
    (references (shape r n)+1)*(width K n+1) < 2^(pointerWidth (width K n)) := by
  let W := width K n
  let Q := 2^W
  have qpos : 0<Q := by dsimp [Q]; positivity
  have side := sum_fits n K
  have volume := volume_fits n K
  change (∑i,n i)<Q at side
  change (∏i,n i)<Q at volume
  have wq : W+1≤Q := Nat.lt_two_pow_self
  have rq : r+1≤Q := (reference_scale r n K).trans ((Nat.le_succ W).trans wq)
  have count := reference_bound (shape r n) (shape_positive r n pos)
  rw [(shape_size r n).1,(shape_size r n).2,shape_length] at count
  have bound : references (shape r n) ≤ 131*Q^3 := by
    calc
      _ ≤ 131*(r+1)*(∏i,n i)*((∑i,n i)+1) := count
      _ ≤ 131*Q*Q*Q := by gcongr; omega
      _ = _ := by ring
  have paid : (references (shape r n)+1)*(W+1) ≤ 132*Q^4 := by
    calc
      _ ≤ (131*Q^3+1)*Q := Nat.mul_le_mul (Nat.succ_le_succ bound) wq
      _ ≤ _ := by
        obtain ⟨v,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt qpos)
        rw [eq]
        simp only [Nat.succ_eq_add_one]
        ring_nf; omega
  apply paid.trans_lt
  have up : 132*Q^4 < 256*Q^4 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos qpos _)
  apply up.trans_le
  change 2^8*(2^W)^4 ≤ 2^(pointerWidth W)
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold pointerWidth
  omega

theorem graph_extent (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (p a : ℕ) (f : Box n → Word p) :
    (build r n p a f).gates < 2^(pointerWidth (width (a+p) n)) := by
  let W := width (a+p) n
  let Q := 2^W
  have posQ : 0<Q := by dsimp [Q]; positivity
  have s := sum_fits n (a+p)
  have b := volume_fits n (a+p)
  have scale := reference_scale r n (a+p)
  have wq : W<Q := Nat.lt_two_pow_self
  have nr : r+2≤Q := by change r+1≤W at scale; omega
  rw [built _ _ pos,numerator_gates]
  have double : 2*(∑i,n i) ≤ 2*Q := Nat.mul_le_mul_left _ s.le
  have sq : (r+2)*(∏i,n i) ≤ Q*Q := Nat.mul_le_mul nr b.le
  have crude : 2*Q+Q*Q ≤ 4*Q^2 := by
    obtain ⟨v,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posQ)
    rw [eq]; simp only [Nat.succ_eq_add_one]; ring_nf; omega
  apply ((Nat.add_le_add double sq).trans crude).trans_lt
  change 2^2*(2^W)^2 < 2^(pointerWidth W)
  rw [←pow_mul,←pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold pointerWidth
  omega

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.table_extent
#print axioms Paper7.DenseNewton.AddressArithmetic.graph_extent
