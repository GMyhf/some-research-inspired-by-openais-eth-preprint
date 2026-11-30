import Paper7.DenseMarginalAddresses
import Paper7.MainUniformTupleWords
import Paper7.MainUniformWordFold
import Paper7.MainUniformSumDispatch

/-! Fixed ordinary machines for totals and pinned marginals of a
canonical dense input, including the actual source offset of each
word. The input has three dimensions followed by the raw value bank. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open scoped BigOperators
attribute [local irreducible] Computes Prints

structure Source where
  q : ℕ
  arity : ℕ
  width : ℕ
  colors : 0 < q
  bits : 0 < width
  value : (Fin arity → Fin q) → ℤ

namespace Source
def count (p : Source) := p.q ^ p.arity
def row (p : Source) (j : Fin p.count) := p.value (finFunctionFinEquiv.symm j)
def bank (p : Source) := Words.bank p.width p.count (Words.expansion p.row)
def file (p : Source) := pair (tally p.q) (pair (tally p.arity) (pair (tally p.width) p.bank))

theorem measured : N file count := by
  have data := (copy file).second.second.second.length_.computes
  have result := quot data (show N file width from (copy file).computes.second.second.first) Source.bits
  exact result.congr (fun p => by change tally (p.bank.length / p.width) = _
                                  rw [bank, Words.size, Nat.mul_div_cancel _ p.bits])

theorem read {α : Type} {s : α → Files.Word} (p : α → Source)
    (i : (x : α) → Fin (p x).count) (src : Computes s (file ∘ p))
    (index : N s (fun x => (i x).val)) : Words.Out s (width ∘ p) (fun x => (p x).row (i x)) :=
  Words.read s (width ∘ p) (count ∘ p) (fun x => (p x).row) i src.second.second.first index src.second.second.second

theorem total_file : Words.Out file width (fun p => total p.value) := by
  let at_ := SumDispatch.key file (n := count)
  have original : Computes at_ (file ∘ Sigma.fst) := (copy at_).computes.first
  have entry := read (Sigma.fst : SumDispatch.Item count → Source) Sigma.snd original (copy at_).computes.second
  have fold := Words.Fold.apply_ file width count row false Source.bits (fun p => Nat.pow_pos p.colors)
    (copy file).computes.second.second.first measured entry
  apply fold.congr
  intro p
  exact congrArg (fun z : ℤ => NativeBinary.encode p.width (z : FinitePrecision.Word p.width))
    (finFunctionFinEquiv.symm.sum_comp p.value)
end Source

structure Pin where
  input : Source
  port : Fin input.arity
  label : Fin input.q

namespace Pin
def file (x : Pin) := pair x.input.file (pair (tally x.port.val) (tally x.label.val))
def lo (x : Pin) := low x.input.q x.port
def hi (x : Pin) := high x.input.q x.port
def count (x : Pin) := x.hi * x.lo

theorem low_file : N file lo := by
  let src := (copy file).computes
  exact TupleWords.Grid.power file (fun x => x.input.q) (fun x => x.port.val) (fun x => x.input.count)
    (fun x => x.input.colors) (fun x => Nat.pow_le_pow_right x.input.colors x.port.isLt.le)
    src.first.first src.second.first (src.first.then_ (Source.measured.reindex input))

theorem high_file : N file hi := by
  let src := (copy file).computes
  exact TupleWords.Grid.power file (fun x => x.input.q) (fun x => x.input.arity - (x.port.val + 1))
    (fun x => x.input.count) (fun x => x.input.colors)
    (fun x => Nat.pow_le_pow_right x.input.colors (Nat.sub_le ..)) src.first.first
    (minus src.first.second.first (plus src.second.first (const file 1)))
    (src.first.then_ (Source.measured.reindex input))

abbrev At := SumDispatch.Item count
def key := SumDispatch.key file (n := count)
def index (z : At) : Fin z.1.input.count := insert z.1.port z.1.label z.2

theorem index_file : N key (fun z => (index z).val) := by
  let all_ := (copy key).computes
  have stride := all_.first.then_ (low_file.reindex Sigma.fst)
  have pos (z : At) : 0 < z.1.lo := Nat.pow_pos z.1.input.colors
  exact plus (rem_ all_.second stride pos) (mul stride (plus all_.first.second.second
    (mul all_.first.first.first (quot all_.second stride pos))))

theorem marginal_file : Words.Out file (Source.width ∘ input) (fun x => marginal x.input.value x.port x.label) := by
  let all_ := (copy key).computes
  have row := Source.read (fun z : At => z.1.input) index all_.first.first index_file
  have fold := Words.Fold.apply_ file (Source.width ∘ input) count
    (fun x j => x.input.row (insert x.port x.label j)) false (fun x => x.input.bits)
    (fun x => Nat.mul_pos (Nat.pow_pos x.input.colors) (Nat.pow_pos x.input.colors))
    (copy file).computes.first.second.second.first (mul high_file low_file) row
  apply fold.congr
  intro x
  exact congrArg (fun z : ℤ => NativeBinary.encode x.input.width (z : FinitePrecision.Word x.input.width))
    (fiber_sum x.input.value x.port x.label)

end Pin
end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.Source.total_file
#print axioms Paper7.DenseMarginalFile.Pin.index_file
#print axioms Paper7.DenseMarginalFile.Pin.marginal_file
