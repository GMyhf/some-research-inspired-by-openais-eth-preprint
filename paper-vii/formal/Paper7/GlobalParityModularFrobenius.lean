import Paper7.GlobalParityPolynomialEuclid
import Paper7.NormalBarrierBinaryModulusTrace

/-! Bounded residues used by the prescribed-degree GB6 irreducibility test.
Every squaring uses the trial modulus itself, including reducible trials. -/
namespace Paper7.GlobalParityModularFrobenius
open Polynomial GlobalParityExactDegree GlobalParityPolynomialEuclid
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis

def xWord (v : Row (n+1)) : Row (n+1) := push v (oneWord n) 0

theorem x_value (v : Row (n+1)) : decode v (xWord v) = AdjoinRoot.mk (divisor v) X := by
  rw [xWord, decode_push, one_word, C_0, add_zero, mul_one]

def squares (v : Row (n+1)) : ℕ → Row (n+1)
  | 0 => xWord v
  | j+1 => let prev := squares v j; (multiply v prev prev).1

theorem squares_value (v : Row (n+1)) (j : ℕ) :
    decode v (squares v j) = (AdjoinRoot.mk (divisor v) X) ^ (2^j) := by
  induction j with
  | zero => simpa using x_value v
  | succ j ih =>
    rw [squares, (multiply_exact ..).1, ih, pow_succ 2 j, pow_mul, pow_two]

def difference (v : Row (n+1)) (j : ℕ) := addRow (squares v j) (xWord v)

theorem difference_value (v : Row (n+1)) (j : ℕ) :
    decode v (difference v j) = AdjoinRoot.mk (divisor v) (frobeniusTest j) := by
  change AdjoinRoot.mk (divisor v) (polyWord (addRow _ _)) = _
  rw [poly_add, map_add, ← decode, ← decode, squares_value, x_value, frobeniusTest,
    CharTwo.sub_eq_add, map_add, map_pow]

theorem coprime_residue (v : Row (n+1)) (j : ℕ) :
    IsCoprime (divisor v) (polyWord (difference v j)) ↔ IsCoprime (divisor v) (frobeniusTest j) := by
  have zero : AdjoinRoot.mk (divisor v) (frobeniusTest j - polyWord (difference v j)) = 0 := by
    rw [map_sub, ← difference_value, decode, sub_self]
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_eq_zero.mp zero
  have sum : frobeniusTest j = polyWord (difference v j) + divisor v * q := by
    rw [← hq]; ring
  rw [sum]
  constructor
  · intro hr
    exact (hr.symm.add_mul_left_left q).symm
  · intro hr
    exact (hr.symm.of_add_mul_left_left).symm

theorem residue_size (v : Row k) : size (polyWord v) ≤ k := by
  classical
  by_cases hz : polyWord v = 0
  · simp [size, hz]
  · have bound : (polyWord v).degree < k := fromFn_degree_lt _
    rw [degree_eq_natDegree hz, Nat.cast_lt] at bound
    rw [size, if_neg hz]; omega

theorem initial_cost (v : Row (n+1)) (r : Row (n+1)) :
    cost (divisor v, polyWord r) ≤ 2*(n+1)+1 := by
  have h := residue_size r
  have nz := (divisor_monic v).ne_zero
  change size (divisor v) + size (polyWord r) ≤ _
  rw [size, if_neg nz, divisor_degree]; omega

theorem bounded_decision (v : Row (n+1)) (j : ℕ) :
    let g := run (divisor v, polyWord (difference v j)) (2*(n+1)+1)
    g.1=1 ∨ g.2=1 ↔ IsCoprime (divisor v) (frobeniusTest j) :=
  (decision _ _ (initial_cost _ _)).trans (coprime_residue _ _)

#print axioms bounded_decision
end Paper7.GlobalParityModularFrobenius
