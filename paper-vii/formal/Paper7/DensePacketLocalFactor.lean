import Paper7.DensePacketRingFiles
import Paper7.DenseRootPacketStream

/-! Actual indexed factor files for the E4 packet enumerator. The
prepared table stores two column marginals, the first row marginal and
its signed difference, and the kernel at one declared probe. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeValueOracle MainUniform MainUniform.Numbers CircuitBlocks.Boundary.BlockEntry
open scoped BigOperators
attribute [local irreducible] Computes Prints

structure Packet where
  s : ℕ
  w : ℕ
  ell : ℕ
  rows : ℕ
  cols : ℕ
  a : Fin rows → Bool → Element s w ell
  c : Fin cols → Bool → Element s w ell
  K : Fin rows → Fin cols → Element s w ell

namespace Packet
abbrev R (p : Packet) := Element p.s p.w p.ell

def bank (p : Packet) {n : ℕ} (f : Fin n → p.R) : Factors.Bank := ⟨p.s,p.w,p.ell,n,f⟩
def row0 (p : Packet) := p.bank (fun i => p.a i false)
def delta (p : Packet) := p.bank (fun i => p.a i true - p.a i false)
def column (p : Packet) (b : Bool) := p.bank (fun j => p.c j b)
def matrix (p : Packet) := p.bank (fun j : Fin (p.rows*p.cols) => p.K (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
def file (p : Packet) := pair (head p.s p.w p.ell) (pair (block p.s p.w p.ell 0) (pair (tally p.rows) (pair (tally p.cols)
  (pair p.row0.file (pair p.delta.file (pair (p.column false).file (pair (p.column true).file p.matrix.file)))))))

theorem read {α : Type} {src : α → Files.Word} (p : α → Factors.Bank) (i : (x : α) → Fin (p x).N)
    (tape : Computes src (Factors.Bank.file ∘ p)) (index : N src (fun x => (i x).val)) :
    Out src (fun x => (p x).s) (fun x => (p x).w) (fun x => (p x).ell) (fun x => (p x).factor (i x)) :=
  (tape.both index).then_ (Factors.reader.computes.reindex (fun x => (⟨p x,i x⟩ : Factors.At)))

structure Masked where
  p : Packet
  h : ℕ
namespace Masked
def file (x : Masked) := pair x.p.file (MaskFile.mask x.p.cols x.h)
def bit (x : Masked) := digits x.p.cols x.h
def sum_ (x : Masked) (i : Fin x.p.rows) := ∑ j, if x.bit j then x.p.K i j else 0
def row (x : Masked) (i : Fin x.p.rows) := x.p.a i false + (x.p.a i true - x.p.a i false)*x.sum_ i

theorem bits_file {α : Type} {src : α → Files.Word} (x : α → Masked) (j : (y : α) → Fin (x y).p.cols)
    (tape : Computes src (file ∘ x)) (index : N src (fun y => (j y).val)) :
    Computes src (fun y => [(x y).bit (j y)]) :=
  FilterRank.bit_ src (fun y => (x y).p.cols) (fun y => (x y).bit) j
    (tape.second.congr (fun _ => NativeBinary.low_digits ..)) index

abbrev RQ := SumDispatch.Item (fun x : Masked => x.p.rows)
abbrev CQ := SumDispatch.Item (fun x : Masked => x.p.cols)
def rkey := SumDispatch.key file (n := fun x : Masked => x.p.rows)
def ckey := SumDispatch.key file (n := fun x : Masked => x.p.cols)

theorem column_file : Out ckey (fun z => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell)
    (fun z => z.1.p.c z.2 (z.1.bit z.2)) := by
  have ctx := (copy ckey).computes
  have b := bits_file Sigma.fst Sigma.snd ctx.first ctx.second
  have t := ctx.first.first.second.second.second.second.second.second
  have off := read (fun z : CQ => z.1.p.column false) Sigma.snd t.first ctx.second
  have on_ := read (fun z : CQ => z.1.p.column true) Sigma.snd t.second.first ctx.second
  apply (Loops.choose b on_ off).congr
  intro z
  change (if z.1.bit z.2 then block _ _ _ (z.1.p.c z.2 true) else block _ _ _ (z.1.p.c z.2 false)) =
    block _ _ _ (z.1.p.c z.2 (z.1.bit z.2))
  cases z.1.bit z.2 <;> rfl

theorem sum_file : Out rkey (fun z => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell)
    (fun z => z.1.sum_ z.2) := by
  have ctx := (copy rkey).computes
  let n := fun z : RQ => z.1.p.cols
  let sub := SumDispatch.key rkey (n:=n)
  let masked := fun z : SumDispatch.Item n => z.1.1
  let j := fun z : SumDispatch.Item n => z.2
  let i := fun z : SumDispatch.Item n => z.1.2
  have input := (copy sub).computes
  have tape := input.first.first
  have idx := plus input.second (mul tape.first.second.second.second.first input.first.second)
  let loc := fun z : SumDispatch.Item n => finProdFinEquiv (i z,j z)
  have ix : N sub (fun z => (loc z).val) := by
    apply idx.congr; intro z; rfl
  have K := read (fun z : SumDispatch.Item n => (masked z).p.matrix) loc
    tape.first.second.second.second.second.second.second.second.second ix
  have bit_ := bits_file masked j tape input.second
  let term := fun (z : RQ) (j : Fin (n z)) => if z.1.bit j then z.1.p.K z.2 j else 0
  have entry : Out sub (fun z => (masked z).p.s) (fun z => (masked z).p.w) (fun z => (masked z).p.ell) (fun z => term z.1 z.2) := by
    apply (Loops.choose bit_ K tape.first.second.first).congr
    intro z
    let P := (masked z).p
    change (if (masked z).bit (j z) then block P.s P.w P.ell
      (P.K (finProdFinEquiv.symm (finProdFinEquiv (i z,j z))).1 (finProdFinEquiv.symm (finProdFinEquiv (i z,j z))).2)
      else block P.s P.w P.ell 0) = block P.s P.w P.ell (if (masked z).bit (j z) then P.K (i z) (j z) else 0)
    rw [Equiv.symm_apply_apply]
    cases (masked z).bit (j z) <;> rfl
  exact DensePacketRing.sum_file (fun z : RQ => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell) n term
    ctx.first.first.first ctx.first.first.second.first ctx.first.first.second.second.second.first entry

theorem row_file : Out rkey (fun z => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell) (fun z => z.1.row z.2) := by
  have ctx := (copy rkey).computes
  have t := ctx.first.first.second.second.second.second
  have zero_ := read (fun z : RQ => z.1.p.row0) Sigma.snd t.first ctx.second
  have diff := read (fun z : RQ => z.1.p.delta) Sigma.snd t.second.first ctx.second
  have prod := operation (fun z : RQ => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell) true _ _ ctx.first.first.first diff sum_file
  exact operation _ _ _ false _ _ ctx.first.first.first zero_ prod

def factor (z : Masked) : Fin z.p.cols ⊕ Fin z.p.rows → z.p.R
  | .inl j => z.p.c j (z.bit j)
  | .inr i => z.row i

theorem factor_file : Out (SumDispatch.key file (n:=fun z : Masked => z.p.cols+z.p.rows))
    (fun z => z.1.p.s) (fun z => z.1.p.w) (fun z => z.1.p.ell) (fun z => z.1.factor (finSumFinEquiv.symm z.2)) :=
  SumDispatch.apply_ file (fun z => z.p.cols) (fun z => z.p.rows) (fun z i => block z.p.s z.p.w z.p.ell (z.factor i))
    (copy file).computes.first.second.second.second.first column_file row_file

end Masked
end Packet
end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.Packet.Masked.factor_file
