import CanonicalCountWord
import Mathlib.Data.Nat.Size

namespace SharpETH.Crosswalk
open SharpETH.Output

theorem value_bits (n : Nat) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n hb ih =>
      rw [Nat.bits_append_bit n b hb]
      cases b <;> simp [value, ih, Nat.bit, Nat.add_comm]

theorem value_countWord (n : Nat) : value (countWord n) = n := by
  by_cases hn : n = 0
  · subst n; rfl
  · simp [countWord, hn, value_bits]

theorem any_false_iff_value_zero (w : List Bool) :
    w.any id = false ↔ value w = 0 := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
      cases b <;> simp [value, ← ih, List.any_cons]

theorem countWord_answer (n : Nat) :
    (countWord n).any id = decide (0 < n) := by
  by_cases hn : n = 0
  · subst n; rfl
  · have h0 : (countWord n).any id ≠ false := by
      rw [ne_eq, any_false_iff_value_zero, value_countWord]
      exact hn
    have h1 : (countWord n).any id = true := by cases h : (countWord n).any id <;> simp_all
    simp [h1, Nat.pos_of_ne_zero hn]

theorem countWord_length (n k : Nat) (bound : n ≤ 2^k) :
    (countWord n).length ≤ k + 1 := by
  by_cases hn : n = 0
  · subst n; simp [countWord]
  · rw [countWord, if_neg hn, Nat.size_eq_bits_len, Nat.size_le]
    rw [Nat.pow_succ]
    have hp : 0 < (2 : Nat)^k := by positivity
    omega

#print axioms value_countWord
#print axioms countWord_answer
#print axioms countWord_length
end SharpETH.Crosswalk
