import Paper7.OrdinaryMenuFillOrder
import Paper7.OrdinaryMenuFilterFiles
import Paper7.OrdinaryMenuSigmaFiles
import Paper7.NativeValueChoiceBudgets

/-! Count the genuine parity-correction pairs in each column and the
remaining equal-class fresh units in every row. Names are ordinals in
the original alphabet; both aggregate counts are physical prefix sums. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FillFiles
open SourceFilling NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes
namespace Data
abbrev Col:=(p:Data)×Fin p.n
abbrev Cell:=(z:Col)×Fin z.1.n
variable (s:Data→Files.Word)
def colFile:=indexed s Data.n
def cellFile:=indexed (colFile s) (fun z:Col=>z.1.n)
variable (width_:Num s Data.n) (head_:Num s Data.H) (weights:Num (cellFile s) (fun z:Cell=>z.1.1.weight z.1.2 z.2))
include weights in
theorem mark_:Flag (cellFile s) (fun z:Cell=>z.1.1.odd z.1.2 z.2):=by
  let S:=cellFile s
  have parity:=Capped.totalize (rem_ weights.computes (const S 2) (fun _=>by decide))
  apply (Capped.totalize (equals parity.computes (const S 1))).congr;intro z
  exact congrArg (fun v:Bool=>[v]) (decide_eq_decide.mpr Nat.odd_iff.symm)
include width_ weights in
theorem odd_bank:Prints (colFile s) (fun z:Col=>List.ofFn (z.1.odd z.2)):=
  vector (colFile s) (fun z:Col=>z.1.n) (fun z=>z.1.odd z.2) ((copy (colFile s)).first.then_ (width_.reindex Sigma.fst)) (mark_ s weights)
include width_ weights in
theorem pair_file:Num (colFile s) (fun z:Col=>z.1.pairs z.2):=by
  have m:=MaskFiles.cardinal (fun z:Col=>z.1.odd z.2) ((copy (colFile s)).first.then_ (width_.reindex Sigma.fst)) (odd_bank s width_ weights)
  exact Capped.totalize (quot m.computes (const (colFile s) 2) (fun _=>by decide))
include head_ weights in
theorem residual:Num (cellFile s) (fun z:Cell=>z.1.1.fill z.1.2 z.2):=by
  let S:=cellFile s
  have δ:=NativeDfsLeaf.MaskFile.choose (mark_ s weights) (constant S [true]) (constant S [])
  have δ':Num S (fun z:Cell=>if Odd (z.1.1.weight z.1.2 z.2) then 1 else 0):=by
    apply δ.congr;intro z;change (if decide _ then [true] else [])=_
    by_cases h:Odd (z.1.1.weight z.1.2 z.2) <;>simp [h,tally]
  have H:=((copy S).first.first.then_ (head_.reindex (fun z:Cell=>z.1.1)))
  exact Capped.totalize (quot (minus H.computes (plus weights.computes δ'.computes)) (const S 2) (fun _=>by decide))
include width_ weights in
theorem pairs_total:Num s allPairs:=ChoiceGrid.sum_file pairs width_ (pair_file s width_ weights)
include width_ head_ weights in
theorem column_total:Num (colFile s) (fun z:Col=>∑r,z.1.fill z.2 r):=
  ChoiceGrid.sum_file (fun z:Col=>z.1.fill z.2) ((copy (colFile s)).first.then_ (width_.reindex Sigma.fst)) (residual s head_ weights)
include width_ head_ weights in
theorem size:Num s fresh:=Capped.totalize (plus (pairs_total s width_ weights).computes
  (ChoiceGrid.sum_file (fun p:Data=>fun c:Fin p.n=>∑r,p.fill c r) width_ (column_total s width_ head_ weights)).computes)
end Data
end Paper7.OrdinaryMenuPublic.FillFiles
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.size
