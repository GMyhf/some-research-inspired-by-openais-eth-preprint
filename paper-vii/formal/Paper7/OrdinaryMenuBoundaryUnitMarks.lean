import Paper7.OrdinaryMenuWireHeight

/-! Recover a full-class filler repetition number from its original
fresh-unit ordinal. Correction units occupy a separate prefix and
have no distinguished positive-boundary address. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceFilling
open scoped Classical
attribute [local irreducible] Prints Computes
namespace FillFiles.Data
theorem residualIndex : Num fillKey (fun z:FillKey=>(secondFill z).2.val) := by
  let s := colFile raw
  have data_ : Prints fillKey (fun q=>SigmaFiles.key_ s (fun z:Col=>z.1.n) (fun z:Col=>z.1.fill z.2) (inFill q)) :=
    ((copy fillKey).first.both residualColumn).both residualOrdinal
  have dec := SigmaFiles.decode s (fun z:Col=>z.1.n) (fun z:Col=>z.1.fill z.2)
    ((copy s).first.then_ (raw_width.reindex Sigma.fst)) (residual raw raw_height raw_weight) false
  exact data_.then_ (dec.reindex inFill)
end FillFiles.Data

namespace Boundary.UnitMarks
open FillFiles
structure Query where
  data_ : Data
  limit : ℕ
  unit : Fin data_.fresh
def key_ (q : Query) : Data.Key := ⟨q.data_,q.unit⟩
def source (q : Query) := pair (Data.loc (key_ q)) (tally q.limit)
def code (d : Data) (limit : ℕ) : New d.L d.H→ℕ
  | .inl _ => 0
  | .inr ⟨_,_,j⟩ => if j.val<limit then j.val+1 else 0
def value (q : Query) := code q.data_ q.limit (q.data_.added.name q.unit)
theorem correction (d : Data) (bound : ℕ) (j : Fin d.allPairs) :
    value ⟨d,bound,j.castAdd d.allFill⟩=0 := by
  unfold value
  rw [d.correction]
  rfl
theorem repeated (d : Data) (bound : ℕ) (j : Fin d.allFill) :
    value ⟨d,bound,Fin.natAdd d.allPairs j⟩=
      if (Data.secondFill ⟨d,j⟩).2.val<bound then (Data.secondFill ⟨d,j⟩).2.val+1 else 0 := by
  unfold value
  rw [d.extra]
  rfl
theorem file : Num source value := by
  let read := copy source
  have stop := read.first.first.then_ ((Data.pairs_total Data.raw Data.raw_width Data.raw_weight).reindex Query.data_)
  let test := Capped.totalize (lt_ read.first.second.computes stop.computes)
  apply chooseOn source _ (fun x:Query=>decide (x.unit.val<x.data_.allPairs)) test
  · let I := {q:Query//decide (q.unit.val<q.data_.allPairs)=true}
    apply (Capped.totalize (const (source∘(Subtype.val:I→Query)) 0)).congr
    intro q
    let i : Fin q.val.data_.allPairs := ⟨q.val.unit.val,of_decide_eq_true q.property⟩
    have same : i.castAdd q.val.data_.allFill=q.val.unit := Fin.ext rfl
    exact congrArg tally (by simpa only [same] using (correction q.val.data_ q.val.limit i).symm)
  · let I := {q:Query//decide (q.unit.val<q.data_.allPairs)=false}
    let rem (q:I) : Data.FillKey := ⟨q.val.data_,⟨q.val.unit.val-q.val.data_.allPairs,by
      have cap := q.val.unit.isLt
      change _<q.val.data_.allPairs+q.val.data_.allFill at cap
      have skip := of_decide_eq_false q.property
      omega⟩⟩
    let src := source∘(Subtype.val:I→Query)
    have data_ : Prints src (Data.fillKey∘rem) :=
      (read.first.first.both (Capped.totalize (minus read.first.second.computes stop.computes))).reindex Subtype.val
    have idx := data_.then_ (Data.residualIndex.reindex rem)
    have yes := Capped.totalize (lt_ idx.computes (read.second.reindex (Subtype.val:I→Query)).computes)
    apply (NativeDfsLeaf.MaskFile.choose yes idx.successor (Capped.totalize (const src 0))).congr
    intro q
    have early : q.val.data_.allPairs≤q.val.unit.val := Nat.le_of_not_gt (of_decide_eq_false q.property)
    have eq_ : Fin.natAdd q.val.data_.allPairs (rem q).2=q.val.unit := Fin.ext (Nat.add_sub_of_le early)
    have out := repeated q.val.data_ q.val.limit (rem q).2
    rw [eq_] at out
    let n:=(Data.secondFill (rem q)).2.val
    change value q.val=(if n<q.val.limit then n+1 else 0) at out
    change (if decide (n<q.val.limit) then tally (n+1) else tally 0)=tally (value q.val)
    rw [out]
    by_cases h:n<q.val.limit <;>simp [h]

end Boundary.UnitMarks
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.residualIndex
#print axioms Paper7.OrdinaryMenuPublic.Boundary.UnitMarks.file
