import Paper7.DenseLateDivisionComplete

/-! The one-layer algorithm reads a public window in each original
little-endian input, and outputs exactly the public zero suffix and
computed low-precision word. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

def divided (p b : ℕ) (z : ℤ) : ℤ := lifted p z / (2 : ℤ)^b

theorem window_file {α : Type} (p b r : α → ℕ) (fit : ∀ x, b x + r x ≤ p x) :
    Computes (fun z : α × ℤ => pair (pair (tally (b z.1)) (tally (r z.1))) (scalar (p z.1) z.2))
      (fun z => scalar (r z.1) (divided (p z.1) (b z.1) z.2)) := by
  let src := fun z : α × ℤ => pair (pair (tally (b z.1)) (tally (r z.1))) (scalar (p z.1) z.2)
  let val_ := fun z : α × ℤ => (z.2 : Word (p z.1)).val
  let lo := fun z : α × ℤ => BitStream.low (b z.1) (val_ z) []
  let mid := fun z : α × ℤ => BitStream.low (r z.1) (val_ z / 2^b z.1) []
  let hi := fun z : α × ℤ => BitStream.low (p z.1 - (b z.1 + r z.1)) (val_ z / 2 ^ b z.1 / 2 ^ r z.1) []
  have old := (copy src).computes
  have raw : Computes src (fun z => lo z ++ (mid z ++ hi z)) := by
    apply old.second.congr
    intro z
    let tail := p z.1 - (b z.1 + r z.1)
    have eq_ : p z.1 = b z.1 + (r z.1 + tail) := by have := fit z.1; dsimp only [tail]; omega
    change BitStream.low (p z.1) (val_ z) [] = _
    conv_lhs => rw [eq_,NativeBinaryGeometrySplit.low_split,NativeBinaryGeometrySplit.low_split (r z.1)]
  have len0 := old.first.first.congr (show ∀ z : α×ℤ, tally (b z.1) = tally (lo z).length from fun z => by
    simp only [lo,BitStream.low_length,List.length_nil,Nat.add_zero])
  have len1 := old.first.second.congr (show ∀ z : α×ℤ, tally (r z.1) = tally (mid z).length from fun z => by
    simp only [mid,BitStream.low_length,List.length_nil,Nat.add_zero])
  apply (between len0 len1 raw).congr
  intro z
  change _ = NativeBinary.encode (r z.1) ((((val_ z : ℕ) : ℤ) / (2 : ℤ)^b z.1 : ℤ) : Word (r z.1))
  rw [show (2 : ℤ)^b z.1 = ((2 ^ b z.1 : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv, Int.cast_natCast, NativeBinary.encode_cast]

theorem scale_file {α : Type} {s : α → Files.Word} (B r : α → ℕ) (z : α → ℤ)
    (pad : N s B) (input : Words.Out s r z) :
    Computes s (fun x => NativeBinary.encode (B x+r x) (appendZeros (B x) (r x) (z x : Word (r x)))) := by
  apply ((zeros_file pad).append input).congr
  intro x
  let k := B x
  let n := (z x : Word (r x)).val
  have output : appendZeros k (r x) (z x : Word (r x)) = ((2 ^ k * n : ℕ) : Word (k+r x)) := by
    simp only [appendZeros,n,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [output,NativeBinary.encode_cast,NativeBinaryGeometrySplit.low_split,← NativeBinary.low_mod k,
    Nat.mul_mod_right,NativeBinary.low_zero,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rfl

end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.window_file
#print axioms Paper7.DenseMarginalFile.scale_file
