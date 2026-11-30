import Paper7.OrdinaryMenuBoundaryUnitMarks
import Paper7.OrdinaryMenuBoundaryReserved
import Paper7.OrdinaryMenuBoundaryLiteralNumbers

/-! Test a genuine source half-wire for its reserved positive-clause
number. A zero output denotes an unreserved wire, including every old
wire and every free-variable half of a fresh unit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open LiteralFiles SourceFormula
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Edge := WireHeight.Edge copies_
abbrev wireFile := WireHeight.file copies_
def encode : Option ℕ→ℕ
  | none => 0
  | some n => n+1
def value (v : Edge) : ℕ := encode (wireMark (sideOwner v.1.F) (rows v.1) (cols v.1)
  ((WireHeight.names copies_ v.1).name v.2))
theorem old_value (p : Formula) (j : Fin (M0 p)) :
    value ⟨p,j.castAdd (WireHeight.suffix copies_ p)⟩=0 := by
  unfold value
  rw [WireHeight.name_old]
  rfl
def unitQuery (p : Formula) (j : Fin (WireHeight.suffix copies_ p)) : UnitMarks.Query :=
  ⟨data_ p,2*copies_ p,(WireHeight.newWord copies_ p j).1⟩
theorem fresh_value (p : Formula) (j : Fin (WireHeight.suffix copies_ p)) :
    value ⟨p,Fin.natAdd (M0 p) j⟩=if finTwoEquiv (WireHeight.newWord copies_ p j).2 then
      UnitMarks.value (unitQuery p j) else 0 := by
  unfold value
  rw [WireHeight.name_fresh]
  let d := data_ p
  let n := WireHeight.newWord copies_ p j
  change encode (wireMark _ _ _ (Sum.inr (d.added.name n.1,finTwoEquiv n.2)))=
    if finTwoEquiv n.2 then UnitMarks.code d (2*copies_ p) (d.added.name n.1) else 0
  cases side : finTwoEquiv n.2
  · cases d.added.name n.1 <;>rfl
  · rcases d.added.name n.1 with pair_|⟨c,r,i⟩
    · rfl
    · change encode (if i.val<2*copies_ p then some i.val else none)=if i.val<2*copies_ p then i.val+1 else 0
      split <;>rfl

theorem wire_labels (b : Bool) : Num wireFile (fun v:Edge=>(WireHeight.label_ copies_ b v).val) :=
  WireHeight.labels copies_ height_file b

private theorem half_tally (e:Fin 2) (n:ℕ):
    (if decide (e.val=1) then tally n else tally 0)=tally (if finTwoEquiv e then n else 0):=by
  fin_cases e <;> rfl

theorem mark_file : Num wireFile value := by
  let S := wireFile
  let read := copy S
  have old := read.first.then_ (wires_.reindex Sigma.fst)
  have test := Capped.totalize (lt_ read.second.computes old.computes)
  apply chooseOn S _ (fun v:Edge=>decide (v.2.val<M0 v.1)) test
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=true}
    apply (Capped.totalize (const (S∘(Subtype.val:I→Edge)) 0)).congr
    intro q
    let old_ : Fin (M0 q.val.1) := ⟨q.val.2.val,of_decide_eq_true q.property⟩
    have same : old_.castAdd (WireHeight.suffix copies_ q.val.1)=q.val.2 := Fin.ext rfl
    exact congrArg tally (by simpa only [same] using (old_value q.val.1 old_).symm)
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=false}
    let j (x:I) : Fin (WireHeight.suffix copies_ x.val.1) := ⟨x.val.2.val-M0 x.val.1,by
      have cap := x.val.2.isLt
      change _<M0 x.val.1+WireHeight.suffix copies_ x.val.1 at cap
      have no := of_decide_eq_false x.property
      omega⟩
    let src := S∘(Subtype.val:I→Edge)
    have no_ : Num src (fun x=>(j x).val) := (Capped.totalize (minus read.second.computes old.computes)).reindex Subtype.val
    have u : Num src (fun x=>(WireHeight.newWord copies_ x.val.1 (j x)).1.val) :=
      Capped.totalize (quot no_.computes (const src 2) (fun _=>by decide))
    have s : Num src (fun x=>(WireHeight.newWord copies_ x.val.1 (j x)).2.val) :=
      Capped.totalize (rem_ no_.computes (const src 2) (fun _=>by decide))
    let make (x:I) := unitQuery x.val.1 (j x)
    have bound := (Capped.totalize (mul (const S 2) (read.first.then_ (copy_file.reindex Sigma.fst)).computes)).reindex (Subtype.val:I→Edge)
    have request : Prints src (UnitMarks.source∘make) :=
      (((read.first.then_ (data_file.reindex Sigma.fst)).reindex (Subtype.val:I→Edge)).both u).both bound
    have seen := request.then_ (UnitMarks.file.reindex make)
    have yes := Capped.totalize (equals s.computes (const src 1))
    apply (NativeDfsLeaf.MaskFile.choose yes seen (Capped.totalize (const src 0))).congr
    intro q
    have past : M0 q.val.1≤q.val.2.val := Nat.le_of_not_gt (of_decide_eq_false q.property)
    have eq_ : Fin.natAdd (M0 q.val.1) (j q)=q.val.2 := Fin.ext (Nat.add_sub_of_le past)
    have out := fresh_value q.val.1 (j q)
    rw [eq_] at out
    let e := (WireHeight.newWord copies_ q.val.1 (j q)).2
    change value q.val=(if finTwoEquiv e then UnitMarks.value (make q) else 0) at out
    change (if decide (e.val=1) then tally (UnitMarks.value (make q)) else tally 0)=tally (value q.val)
    rw [out]
    exact half_tally e _

end Paper7.OrdinaryMenuPublic.Boundary.Literal
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.fresh_value
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.wire_labels
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.mark_file
