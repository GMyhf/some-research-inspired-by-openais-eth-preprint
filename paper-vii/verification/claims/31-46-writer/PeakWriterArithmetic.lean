import Lean

namespace CP131.PeakWriter

/-- A nonzero canonical quotient forces the canonical numerator to reach
the divisor's high offset. No padding assumption is needed here. -/
theorem numerator_high_of_nonzero (a numerator quotient : Nat)
    (equation : numerator = 2^a * quotient) (nonzero : quotient ≠ 0) :
    2^a ≤ numerator := by
  rw [equation]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero)

/-- A mere clock that covers the canonical numerator width transfers the
peak exactly if this executed quotient is known to be nonzero. -/
theorem clock_of_canonical_numerator (a numerator quotient time T : Nat)
    (peak : 2^T ≤ a+1) (equation : numerator = 2^a * quotient)
    (nonzero : quotient ≠ 0) (clock : numerator < 2^time) : 2^T ≤ time := by
  have hm := numerator_high_of_nonzero _ _ _ equation nonzero
  have ht : a < time := by
    apply Nat.lt_of_not_ge
    intro h
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) hm)) clock
  omega

/-- Sharp obstruction for an actual nonunit quotient: the zero numerator
has an exact quotient for arbitrarily large prescribed exponents. -/
theorem zero_numerator_never_forces_width (a : Nat) :
    ∃ numerator quotient : Nat, numerator = 2^a * quotient ∧
      numerator < 2^1 ∧ quotient < 2^1 := by
  exact ⟨0, 0, by simp, by decide, by decide⟩

/-- The denominator itself is not a width witness after projection:
in the modulus 2^p with p ≤ a even zero is a representative of the divisor. -/
theorem projected_divisor (p a : Nat) (h : p ≤ a) : 2^a % 2^p = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.pow_dvd_pow 2 h

#print axioms numerator_high_of_nonzero
#print axioms clock_of_canonical_numerator
#print axioms zero_numerator_never_forces_width
#print axioms projected_divisor
end CP131.PeakWriter

namespace CP131.PeakWriter

/-- Observable same-run contract. The significant bit can lie *above* the
divisor offset. No requirement to write preceding zeros. -/
theorem clock_of_blank_binary_write (before after : Int → Bool) (head base : Int)
    (a numerator quotient width t T : Nat) (peak : 2^T ≤ a+1)
    (equation : numerator = 2^a * quotient) (nonzero : quotient ≠ 0)
    (fits : numerator < 2^width) (origin : head ≤ base)
    (unchanged : ∀ z : Int, head + (t : Int) ≤ z → after z = before z)
    (blank : ∀ i : Nat, i < width → before (base + (i : Int)) = false)
    (encoding : ∀ i : Nat, i < width → after (base + (i : Int)) = numerator.testBit i) :
    2^T ≤ t := by
  obtain ⟨i, hi, bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
    (numerator_high_of_nonzero _ _ _ equation nonzero)
  have iw : i < width := by
    apply Nat.lt_of_not_ge
    intro wi
    have small := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide : 0 < 2) wi)
    rw [Nat.testBit_lt_two_pow small] at bit
    contradiction
  have hit : i + 1 ≤ t := by
    apply Nat.le_of_not_gt
    intro miss
    have same := unchanged (base + (i : Int)) (by omega)
    rw [encoding i iw, blank i iw, bit] at same
    contradiction
  omega

#print axioms clock_of_blank_binary_write
end CP131.PeakWriter
