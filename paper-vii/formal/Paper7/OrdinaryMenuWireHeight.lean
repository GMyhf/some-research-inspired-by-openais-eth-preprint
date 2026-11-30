import Paper7.OrdinaryMenuFillMeaning
import Paper7.OrdinaryMenuPublicBase

/-! Read the two full labels on every real baseline half-wire at any
publicly printed height. Both the positive boundary packing and the
signed packing use the same physical source order for these components. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.WireHeight
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceSeats SourceFilling SourceHost SourceFormula
open scoped Classical
attribute [local irreducible] Prints Computes
variable (copies_ : Formula→ℕ)
def data_ (p : Formula) : FillFiles.Data := ⟨ar p,64,originalLoad p,SourceSeats.height (ar p) (copies_ p)⟩
def names (p : Formula) := wires (b:=copies_ p) (sideOwner p.F) (rows p) (cols p) (places p)
def width (p : Formula) := (names copies_ p).n
abbrev Edge := At (width copies_)
def file := indexed source (width copies_)
def label_ (b : Bool) (v : Edge copies_) : Fin (64^ar v.1) :=
  let q := key (b:=copies_ v.1) (sideOwner v.1.F) (rows v.1) (cols v.1) ((names copies_ v.1).name v.2)
  if b then finFunctionFinEquiv q.2 else finFunctionFinEquiv q.1
private def labelAt (b:Bool) (p:Formula) (j:Fin (width copies_ p)):Fin (64^ar p):=
  label_ copies_ b (⟨p,j⟩:Edge copies_)
private theorem at_key (b:Bool) (v:Edge copies_):labelAt copies_ b v.1 v.2=label_ copies_ b v:=by
  cases v
  rfl
variable (height_file : Num source (fun p=>SourceSeats.height (ar p) (copies_ p)))
include height_file in
theorem data_file : Prints source (fun p=>(data_ copies_ p).raw) :=
  (label_file.both height_file).both fill_raw.second
include height_file in
theorem fresh_units : Num source (fun p=>(data_ copies_ p).fresh) :=
  (data_file copies_ height_file).then_ (FillFiles.Data.raw_size.reindex (data_ copies_))
include height_file in
theorem width_file : Num source (width copies_) :=
  Capped.totalize (plus wires_.computes (mul (fresh_units copies_ height_file).computes (const source 2)))

def oldKey (b : Bool) (v : End) : Fin (64^ar v.1) := if b then tagR v.1 v.2 else tagL v.1 v.2
theorem old_key (b : Bool) : Num half (fun v=>(oldKey b v).val) := by
  cases b
  · exact leftWord
  · exact rightWord
def suffix (p : Formula) := (data_ copies_ p).fresh*2
def newWord (p : Formula) (j : Fin (suffix copies_ p)) := finProdFinEquiv.symm j
theorem name_old (p : Formula) (j : Fin (M0 p)) :
    (names copies_ p).name (j.castAdd (suffix copies_ p))=Sum.inl (wire p j) := by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (j.castAdd (suffix copies_ p)))=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl
theorem name_fresh (p : Formula) (j : Fin (suffix copies_ p)) :
    (names copies_ p).name (Fin.natAdd (M0 p) j)=
      Sum.inr ((data_ copies_ p).added.name (newWord copies_ p j).1,finTwoEquiv (newWord copies_ p j).2) := by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd (M0 p) j))=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl
theorem old_edge (b : Bool) (p : Formula) (j : Fin (M0 p)) :
    label_ copies_ b ⟨p,j.castAdd (suffix copies_ p)⟩=oldKey b ⟨p,j⟩ := by
  unfold label_
  rw [name_old]
  cases b <;>rfl
theorem fresh_edge (b : Bool) (p : Formula) (j : Fin (suffix copies_ p)) :
    label_ copies_ b ⟨p,Fin.natAdd (M0 p) j⟩=
      FillFiles.Data.unitLabel b (finTwoEquiv (newWord copies_ p j).2) ⟨data_ copies_ p,(newWord copies_ p j).1⟩ := by
  let d := data_ copies_ p
  let n := newWord copies_ p j
  let side := finTwoEquiv n.2
  unfold label_
  rw [name_fresh]
  have law := FillFiles.Data.meaning d (evenCol (sideOwner p.F) (rows p) (cols p)) n.1 b side
  apply d.order.name.injective
  apply Eq.trans _ law.symm
  cases b <;>exact finFunctionFinEquiv.symm_apply_apply _

include height_file in
theorem labels (b : Bool) : Num (file copies_) (fun v=>(label_ copies_ b v).val) := by
  let S := file copies_
  let read := copy S
  have old := read.first.then_ (wires_.reindex Sigma.fst)
  let test := Capped.totalize (lt_ read.second.computes old.computes)
  apply chooseOn S _ (fun v:Edge copies_=>decide (v.2.val<M0 v.1)) test
  · let I := {v:Edge copies_//decide (v.2.val<M0 v.1)=true}
    let pick (x:I) : End := ⟨x.val.1,⟨x.val.2.val,of_decide_eq_true x.property⟩⟩
    have bytes : Prints (S∘Subtype.val) (half∘pick) := read.reindex Subtype.val
    apply (bytes.then_ ((old_key b).reindex pick)).congr
    intro x
    have nameEq:(pick x).2.castAdd (suffix copies_ x.val.1)=x.val.2:=Fin.ext rfl
    have labelEq:oldKey b (pick x)=label_ copies_ b x.val:=
      (old_edge copies_ b x.val.1 (pick x).2).symm.trans
        ((congrArg (labelAt copies_ b x.val.1) nameEq).trans (at_key copies_ b x.val))
    exact congrArg (fun y:Fin (64^ar x.val.1)=>tally y.val) labelEq
  · let I := {v:Edge copies_//decide (v.2.val<M0 v.1)=false}
    let j (x:I) : Fin (suffix copies_ x.val.1) := ⟨x.val.2.val-M0 x.val.1,by
      have cap := x.val.2.isLt
      change _<M0 x.val.1+suffix copies_ x.val.1 at cap
      have no := of_decide_eq_false x.property
      omega⟩
    let src := S∘(Subtype.val:I→Edge copies_)
    have no_ : Num src (fun x=>(j x).val) := (Capped.totalize (minus read.second.computes old.computes)).reindex Subtype.val
    have u : Num src (fun x=>(newWord copies_ x.val.1 (j x)).1.val) :=
      Capped.totalize (quot no_.computes (const src 2) (fun _=>by decide))
    have s : Num src (fun x=>(newWord copies_ x.val.1 (j x)).2.val) :=
      Capped.totalize (rem_ no_.computes (const src 2) (fun _=>by decide))
    let start := ((read.first.then_ ((data_file copies_ height_file).reindex Sigma.fst)).reindex (Subtype.val:I→Edge copies_)).both u
    let pos (x:I) : FillFiles.Data.Key := ⟨data_ copies_ x.val.1,(newWord copies_ x.val.1 (j x)).1⟩
    let value (x:I) (e:Bool) := tally (FillFiles.Data.unitLabel b e (pos x)).val
    have val_ (e:Bool) : Prints src (fun x=>value x e) :=
      start.then_ ((FillFiles.Data.label_file b e).reindex pos)
    have yes := Capped.totalize (equals s.computes (const src 1))
    apply (NativeDfsLeaf.MaskFile.choose yes (val_ true) (val_ false)).congr
    intro x
    have past : M0 x.val.1≤x.val.2.val := Nat.le_of_not_gt (of_decide_eq_false x.property)
    have eq_ : Fin.natAdd (M0 x.val.1) (j x)=x.val.2 := Fin.ext (Nat.add_sub_of_le past)
    have labelEq:label_ copies_ b x.val=FillFiles.Data.unitLabel b (finTwoEquiv (newWord copies_ x.val.1 (j x)).2) (pos x):=
      (at_key copies_ b x.val).symm.trans ((congrArg (labelAt copies_ b x.val.1) eq_).symm.trans (fresh_edge copies_ b x.val.1 (j x)))
    change (if decide ((newWord copies_ x.val.1 (j x)).2.val=1) then value x true else value x false)=
      tally (label_ copies_ b x.val).val
    rw [labelEq]
    generalize component : (newWord copies_ x.val.1 (j x)).2=e
    fin_cases e <;>rfl

end Paper7.OrdinaryMenuPublic.LiteralFiles.WireHeight
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.WireHeight.old_edge
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.WireHeight.fresh_edge
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.WireHeight.labels
