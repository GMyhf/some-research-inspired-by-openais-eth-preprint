import Paper7.DenseMarginalIngestion
import Paper7.FinitePrecisionLateKernel

/-! Public binary constants, fixed-width integral recurrence registers,
and the single terminal high-word slice. No register is widened by a
recurrence step. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

theorem pow_word {α : Type} (s : α → Files.Word) (a w : α → ℕ) (fit : ∀ x, a x < w x)
    (exponent : N s a) (width : N s w) : Words.Out s w (fun x => (2 : ℤ) ^ a x) := by
  have first := zeros_file exponent
  have tail := zeros_file (minus width (plus exponent (const s 1)))
  apply ((first.append (constant s [true]).computes).append tail).congr
  intro x
  let k := a x
  let m := w x
  have full : k + 1 + (m - (k + 1)) = m := by have := fit x; dsimp only [k,m]; omega
  have bottom : BitStream.low k (2 ^ k) [] = List.replicate k false := by
    rw [← NativeBinary.low_mod k, Nat.mod_self, NativeBinary.low_zero]
  have middle : BitStream.low (k + 1) (2 ^ k) [] = List.replicate k false ++ [true] := by
    rw [NativeBinaryGeometrySplit.low_split, bottom, Nat.div_self (Nat.two_pow_pos _)]
    rfl
  have small : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  change _ = NativeBinary.encode m (((2 : ℤ) ^ k : ℤ) : Word m)
  rw [show (((2 : ℤ) ^ k : ℤ) : Word m) = ((2 ^ k : ℕ) : Word m) by push_cast; rfl,
    NativeBinary.encode_cast, ← full, NativeBinaryGeometrySplit.low_split, middle, Nat.div_eq_of_lt small, NativeBinary.low_zero]

theorem shift_file {α : Type} {s : α → Files.Word} (a p : α → ℕ) (z : α → ℤ)
    (exponent : N s a) (input : Words.Out s (fun x => a x + p x) z) :
    Computes s (fun x => NativeBinary.encode (p x) (FinitePrecision.publicShift (p x) (a x) (z x : Word (a x + p x)))) := by
  let value := fun x => (z x : Word (a x + p x)).val
  let lo := fun x => BitStream.low (a x) (value x) []
  let hi := fun x => BitStream.low (p x) (value x / 2 ^ a x) []
  have raw : Computes s (fun x => lo x ++ hi x) := input.congr (fun x => NativeBinaryGeometrySplit.low_split ..)
  have fields := (exponent.both raw).then_ (splitAt_ lo hi (fun x => tally (a x))
    (fun x => by simp only [lo,tally,BitStream.low_length,List.length_replicate,List.length_nil,Nat.add_zero])).computes
  apply fields.second.congr
  intro x
  exact (NativeBinary.encode_cast _ _).symm

structure BlendJob where
  width : ℕ
  rounds : ℕ
  bits : 0 < width
  live : 0 < rounds
  c : ℤ
  v : ℤ

namespace BlendJob
def file (x : BlendJob) := pair (tally x.width) (pair (tally x.rounds)
  (pair (scalar x.width x.c) (pair (scalar x.width x.v) (pair (scalar x.width 0) (scalar x.width 1)))))
def frame (x : BlendJob) (j : ℕ) := pair x.file (pair (tally j)
  (pair (scalar x.width (blend x.c x.v j).1) (scalar x.width (blend x.c x.v j).2)))
abbrev At := SumDispatch.Item rounds
def state (z : At) := z.1.frame z.2.val

theorem step : Computes state (fun z => decide (z.2.val + 1 = z.1.rounds) :: z.1.frame (z.2.val + 1)) := by
  have old := (copy state).computes
  let W := width ∘ (Sigma.fst : At → BlendJob)
  have cv := Words.arithmetic state W (fun x => x.1.c) (fun x => x.1.v) .sub
    old.first.second.second.first old.first.second.second.second.first
  have s := Words.arithmetic state W _ (fun x => (blend x.1.c x.1.v x.2.val).1) .mul cv old.second.second.first
  have t := Words.arithmetic state W (fun x => (blend x.1.c x.1.v x.2.val).2) _ .add old.second.second.second s
  have h := Words.arithmetic state W (fun x => x.1.c) (fun x => (blend x.1.c x.1.v x.2.val).2) .mul
    old.first.second.second.first old.second.second.second
  have j := plus (show N state (fun z => z.2.val) from old.second.first) (const state 1)
  exact (equals j old.first.second.first).append (old.first.both (j.both (t.both h)))

theorem computed : Words.Out file width (fun x => (blend x.c x.v x.rounds).1) := by
  have bound (x : BlendJob) (j : ℕ) (valid : j ≤ x.rounds) :
      (x.frame j).length ≤ 20 * (x.file.length + 1) ^ 1 := by
    simp only [file, frame, scalar, NativeDfsLeaf.Product.pair_size, tally, List.length_replicate,
      NativeBinary.encode_length, pow_one]
    omega
  have start : Prints file (fun x => x.frame 0) :=
    (copy file).both ((constant file []).both (copy file).second.second.second.second)
  have finish : Prints (fun x : BlendJob => x.frame x.rounds) (fun x => scalar x.width (blend x.c x.v x.rounds).1) :=
    (copy _).second.second.first
  apply Loops.bounded file _ rounds frame BlendJob.live 20 1 bound 1 1 _ start finish step
  intro x
  simp only [file, NativeDfsLeaf.Product.pair_size, tally, List.length_replicate, Nat.one_mul, pow_one]
  omega
end BlendJob

end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.pow_word
#print axioms Paper7.DenseMarginalFile.shift_file
#print axioms Paper7.DenseMarginalFile.BlendJob.computed
