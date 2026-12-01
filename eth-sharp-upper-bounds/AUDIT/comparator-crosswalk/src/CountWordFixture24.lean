import Mathlib.Data.Nat.Bits
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
def countWord (a : ℕ) : List Bool := if a = 0 then [false] else a.bits
end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
