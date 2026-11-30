import Mathlib.Data.Nat.Bits
import Mathlib.Tactic

namespace SharpETH.Output

def value : List Bool → ℕ
  | [] => 0
  | b::rest => b.toNat + 2 * value rest

def keep (b : Bool) (ys : List Bool) : List Bool :=
  if b = false ∧ ys = [] then [] else b::ys

/-- Remove zeros at the most significant end of a little-endian word.
This is an executable specification, not yet an ordinary-machine trace. -/
def trim : List Bool → List Bool
  | [] => []
  | b::rest => keep b (trim rest)

def countWord (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

def canonicalize (w : List Bool) : List Bool :=
  match trim w with
  | [] => [false]
  | b::rest => b::rest

theorem bits_ne_nil_of_ne_zero (q : ℕ) (h : q ≠ 0) : q.bits ≠ [] := by
  induction q using Nat.binaryRec' with
  | zero => exact (h rfl).elim
  | bit b n hb _ => rw [Nat.bits_append_bit n b hb]; intro hh; cases hh

theorem trim_bits (w : List Bool) : trim w = (value w).bits := by
  induction w with
  | nil => simp [trim,value]
  | cons b rest ih =>
    cases b with
    | false =>
      by_cases hz : value rest = 0
      · simp [trim,value,ih,hz,keep]
      · have he : value (false::rest) = 2 * value rest := by simp [value]
        rw [he,Nat.bit0_bits _ hz,trim,ih]
        simp [keep,bits_ne_nil_of_ne_zero _ hz]
    | true =>
      have he : value (true::rest) = 2 * value rest + 1 := by simp [value,Nat.add_comm]
      rw [he,Nat.bit1_bits,trim,ih]
      simp [keep]

theorem canonicalize_countWord (w : List Bool) :
    canonicalize w = countWord (value w) := by
  unfold canonicalize countWord
  rw [trim_bits]
  by_cases hz : value w = 0
  · simp [hz]
  · rw [if_neg hz]
    have hn := bits_ne_nil_of_ne_zero _ hz
    cases h : (value w).bits with
    | nil => contradiction
    | cons => rfl

theorem prepend_zero_value (u : ℕ) (w : List Bool) :
    value (List.replicate u false ++ w) = 2^u * value w := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp only [List.replicate_succ,List.cons_append,value,Bool.toNat_false,zero_add,ih,pow_succ]
    ring

theorem unused_variable_output (u : ℕ) (w : List Bool) :
    canonicalize (List.replicate u false ++ w) = countWord (2^u * value w) := by
  rw [canonicalize_countWord,prepend_zero_value]

#print axioms bits_ne_nil_of_ne_zero
#print axioms trim_bits
#print axioms canonicalize_countWord
#print axioms prepend_zero_value
#print axioms unused_variable_output

end SharpETH.Output


