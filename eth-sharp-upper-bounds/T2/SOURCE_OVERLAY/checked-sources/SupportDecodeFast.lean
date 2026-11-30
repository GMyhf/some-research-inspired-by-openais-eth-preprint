import SupportCode
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Non-exponential computation of the binomial cutoffs

The recurrence performs one multiplication and one exact division at each
step. This is an executable natural-number routine; a machine-level bit
cost proof must still implement the primitive arithmetic in the chosen
model. Both the number of recurrence stages and operand magnitudes are
explicit rather than inferred from a compiled runtime benchmark.
-/
namespace SharpETH.Compact

def binomial (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => binomial n k * (n-k) / (k+1)

@[simp] theorem binomial_eq_choose (n k : ℕ) :
    binomial n k = n.choose k := by
  induction k with
  | zero => simp [binomial]
  | succ k ih =>
    rw [binomial, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

theorem binomial_numerator_bound (n k : ℕ) :
    binomial n k * (n-k) ≤ 2^n*n := by
  rw [binomial_eq_choose]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.sub_le _ _)

/-- One extra bit suffices even at n=0; multiplication by n
does not cause exponential bit length. -/
theorem binomial_numerator_width (n k : ℕ) :
    binomial n k * (n-k) < 2^(2*n+1) := by
  have h : 2^n*n ≤ (2:ℕ)^(2*n) := by
    rw [Nat.mul_comm 2 n, pow_mul, pow_two]
    have hn : n ≤ (2:ℕ)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
        omega
    exact Nat.mul_le_mul_left _ hn
  exact ((binomial_numerator_bound n k).trans h).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

namespace ChoiceWord

def rankFast : ChoiceWord n d → ℕ
  | .nil => 0
  | .take w => rankFast w
  | @skip n d w =>
      (match d with | 0 => 0 | k+1 => binomial n k) + rankFast w

theorem rank_fast_same (w : ChoiceWord n d) : rankFast w = rank w := by
  induction w with
  | nil => rfl
  | take w ih => exact ih
  | @skip n d w ih => cases d <;> simp [rankFast, rank, offset, ih]


def unrankFast : (n d : ℕ) → ℕ → Option (ChoiceWord n d)
  | 0, 0, 0 => some .nil
  | 0, _, _ => none
  | n+1, 0, r => (unrankFast n 0 r).map .skip
  | n+1, d+1, r =>
      if r < binomial n d then (unrankFast n d r).map .take
      else (unrankFast n (d+1) (r - binomial n d)).map .skip

theorem fast_same (n d r : ℕ) : unrankFast n d r = unrank n d r := by
  induction n generalizing d r with
  | zero => cases d <;> cases r <;> rfl
  | succ n ih =>
    cases d <;> simp only [unrankFast,unrank,binomial_eq_choose,ih]

def decodeWireFast (r : WireIndex n d) : Option (ChoiceWord n d) :=
  unrankFast n d r.val

theorem valid_fast_decode (w : ChoiceWord n d) :
    decodeWireFast (encodeWire w) = some w := by
  unfold decodeWireFast
  rw [fast_same]
  exact decode_encode w

theorem invalid_fast_decode (r : WireIndex n d) :
    decodeWireFast r = none ↔ n.choose d ≤ r.val := by
  unfold decodeWireFast
  rw [fast_same]
  exact invalid_wire_iff r

end ChoiceWord
#print axioms ChoiceWord.rank_fast_same
#print axioms binomial_numerator_width
#print axioms binomial_eq_choose
#print axioms binomial_numerator_bound
#print axioms ChoiceWord.fast_same
#print axioms ChoiceWord.valid_fast_decode
#print axioms ChoiceWord.invalid_fast_decode
end SharpETH.Compact

