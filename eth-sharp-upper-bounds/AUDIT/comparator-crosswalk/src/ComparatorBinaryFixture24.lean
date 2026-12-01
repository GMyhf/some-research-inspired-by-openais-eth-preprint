import Mathlib.Data.Nat.Bits

/-! The definition bodies are copied from the pinned comparator challenge
openai/math 3344da59991ed94f9ba711217b29c1d760badfa6, under Apache-2.0. -/
namespace OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => bitVal b + 2 * toNat bs

end OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
