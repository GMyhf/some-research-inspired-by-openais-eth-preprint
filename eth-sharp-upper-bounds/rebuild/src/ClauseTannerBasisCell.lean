import ClauseTannerZip
import ClauseTannerBits

namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender.TannerZip
open SharpUpper.Canonical.Loop (Computes.selectEmpty)
open NativeDfsLeaf.MaskFile (takeBit)

theorem only_zeros_xor (l r : Word) (width : l.length=r.length) :
    ones (List.zipWith Bool.xor l r)=0 ↔ l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp [ones]
    | cons h t => simp at width
  | cons a l ih =>
    cases r with
    | nil => simp at width
    | cons b r =>
      have h : l.length=r.length := Nat.succ.inj width
      cases a <;> cases b <;> simp [ones, Bool.xor] at ih ⊢ <;> simpa [h] using ih r h

/-- Byte equality is actually computed from two incoming same-length binary
words. One XOR column at a time, no equality oracle. -/
theorem actual_equal_words :
    Computes TannerZip.source (fun a=>[decide (a.val.1=a.val.2)]) := by
  let src := TannerZip.source
  have data := TannerZip.actual_zip Bool.xor
  have seen := data.then_ ((tally_ones.reindex (fun a : TannerZip.Zipped=>
    List.zipWith Bool.xor a.val.1 a.val.2)).computes)
  apply (Computes.selectEmpty seen (constant src [true]).computes (constant src [false]).computes).congr
  intro a
  change (if (tally (ones (List.zipWith Bool.xor a.val.1 a.val.2))).length=0 then [true] else [false]) = _
  by_cases h : a.val.1=a.val.2
  · have zero := (only_zeros_xor _ _ a.property).2 h
    rw [zero,if_pos (by rfl),decide_eq_true h]
  · have nz : ones (List.zipWith Bool.xor a.val.1 a.val.2) ≠ 0 :=
      fun e => h ((only_zeros_xor _ _ a.property).1 e)
    rw [if_neg (by simpa [tally] using nz),decide_eq_false h]

structure BasisRightCell where
  sourceVertex : Word
  shift : Word
  target : Word
  coefficient : Bool
  shiftWidth : sourceVertex.length=shift.length
  targetWidth : sourceVertex.length=target.length

def BasisRightCell.raw (v : BasisRightCell) :=
  pair v.sourceVertex (pair v.shift (pair v.target [v.coefficient]))

def BasisRightCell.edge (v : BasisRightCell) := List.zipWith Bool.xor v.sourceVertex v.shift

/-- Actual right-incidence cell from the graph vertex, retained shift word
and retained local coefficient bit; all inputs are raw, not a passed row. -/
theorem actual_right_cell :
    Computes BasisRightCell.raw (fun v=>[decide (v.edge=v.target) && v.coefficient]) := by
  let src := BasisRightCell.raw
  have raw := copy src
  let q (v : BasisRightCell) : TannerZip.Zipped :=
    ⟨(v.sourceVertex,v.shift),v.shiftWidth⟩
  have data : Computes src BasisRightCell.edge :=
    (raw.first.both raw.second.first).computes.then_ ((TannerZip.actual_zip Bool.xor).reindex q)
  let pair_ (v : BasisRightCell) : TannerZip.Zipped :=
    ⟨(v.edge,v.target),by simpa [BasisRightCell.edge,v.shiftWidth] using v.targetWidth⟩
  have matched := (data.both raw.second.second.first.computes).then_
    (actual_equal_words.reindex pair_)
  let flag := (raw.second.second.second.then_ (substitute (fun v : BasisRightCell=>[v.coefficient])
    (fun b=>if b then [] else [true]))).computes
  apply (Computes.selectEmpty flag matched (constant src [false]).computes).congr
  intro v
  change (if (List.flatMap (fun b=>if b then [] else [true]) [v.coefficient]).length=0
      then [decide (v.edge=v.target)] else [false]) =
    [decide (v.edge=v.target) && v.coefficient]
  cases v.coefficient <;> simp

#print axioms only_zeros_xor
#print axioms actual_equal_words
#print axioms actual_right_cell
end SharpETH.GeneralSender.TannerBits

