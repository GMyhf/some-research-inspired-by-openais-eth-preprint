import Paper7.OrdinaryMenuFillRaw

/-! Recover both incident row labels and the common column label of each
parity-correction component or repeated full-class component. The nested
row sizes come from the real load table. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FillFiles.Data
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceFilling NativePhysicalSlots
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes

abbrev PairKey:=At allPairs
def pairSrc:=indexed raw allPairs
def pairAt (z:PairKey):=(finSigmaFinEquiv (n:=z.1.pairs)).symm z.2
def inColumn (z:PairKey):Col:=⟨z.1,(pairAt z).1⟩
def oddIndex(z:PairKey)(b:Bool):Fin (z.1.o (pairAt z).1):=by
  refine ⟨2*(pairAt z).2.val+b.toNat,?_⟩
  have fit: (pairAt z).2.val < z.1.o (pairAt z).1/2 :=(pairAt z).2.isLt
  cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
def oddRow(z:PairKey)(b:Bool):Fin z.1.n:=physical (z.1.odd (pairAt z).1) (oddIndex z b)
theorem pairColumn:Num pairSrc (fun z:PairKey=>(pairAt z).1.val):=
  SigmaFiles.decode raw n pairs raw_width (pair_file raw raw_width raw_weight) true
theorem pairNumber:Num pairSrc (fun z:PairKey=>(pairAt z).2.val):=
  SigmaFiles.decode raw n pairs raw_width (pair_file raw raw_width raw_weight) false
theorem odd_label(b:Bool):Num pairSrc (fun z:PairKey=>(oddRow z b).val):=by
  have s:Prints pairSrc (fun z=>colFile raw (inColumn z)):=(copy pairSrc).first.both pairColumn
  have bits:=s.then_ ((odd_bank raw raw_width raw_weight).reindex inColumn)
  have width_:=((copy pairSrc).first.then_ (raw_width.reindex Sigma.fst))
  have ix:Num pairSrc (fun z:PairKey=>(oddIndex z b).val):=
    Capped.totalize (plus (mul (const pairSrc 2) pairNumber.computes) (const pairSrc b.toNat))
  exact MaskFiles.locate (fun z:PairKey=>z.1.odd (pairAt z).1) width_ bits (fun z=>oddIndex z b) ix

def colSize(p:FillFiles.Data)(c:Fin p.n):=∑r,p.fill c r
abbrev FillKey:=At allFill
def fillKey:=indexed raw allFill
def firstFill(z:FillKey):=(finSigmaFinEquiv (n:=z.1.colSize)).symm z.2
def inFill(z:FillKey):SigmaFiles.Key (fun q:Col=>q.1.n) (fun q:Col=>q.1.fill q.2):=
  ⟨⟨z.1,(firstFill z).1⟩,(firstFill z).2⟩
def secondFill(z:FillKey):=(finSigmaFinEquiv (n:=z.1.fill (firstFill z).1)).symm (firstFill z).2
theorem residualColumn:Num fillKey (fun z:FillKey=>(firstFill z).1.val):=
  SigmaFiles.decode raw n colSize raw_width (column_total raw raw_width raw_height raw_weight) true
theorem residualOrdinal:Num fillKey (fun z:FillKey=>(firstFill z).2.val):=
  SigmaFiles.decode raw n colSize raw_width (column_total raw raw_width raw_height raw_weight) false
theorem residualRow:Num fillKey (fun z:FillKey=>(secondFill z).1.val):=by
  let s:=colFile raw
  have in_:Prints fillKey (fun q=>SigmaFiles.key_ s (fun z:Col=>z.1.n) (fun z:Col=>z.1.fill z.2) (inFill q)):=
    (((copy fillKey).first.both residualColumn).both residualOrdinal)
  have dec:=SigmaFiles.decode s (fun z:Col=>z.1.n) (fun z:Col=>z.1.fill z.2)
    ((copy s).first.then_ (raw_width.reindex Sigma.fst)) (residual raw raw_height raw_weight) true
  exact in_.then_ (dec.reindex inFill)
abbrev Key:=At fresh
def loc:=indexed raw fresh
def unitLabel (column_:Bool)(b:Bool)(q:Key):Fin q.1.n:=
  if h:q.2.val<q.1.allPairs then
    let z:PairKey:=⟨q.1,⟨q.2.val,h⟩⟩
    if column_ then (pairAt z).1 else oddRow z b
  else
    let z:FillKey:=⟨q.1,⟨q.2.val-q.1.allPairs,by have p:=q.2.isLt;change _<q.1.allPairs+q.1.allFill at p;omega⟩⟩
    if column_ then (firstFill z).1 else (secondFill z).1
theorem label_file (column_ b:Bool):Num loc (fun q=>(unitLabel column_ b q).val):=by
  let s:=loc;let read:=copy s
  have bound:=read.first.then_ ((pairs_total raw raw_width raw_weight).reindex Sigma.fst)
  have test:=Capped.totalize (lt_ read.second.computes bound.computes)
  apply chooseOn s _ (fun q:Key=>decide (q.2.val<q.1.allPairs)) test
  · let I:={q:Key//decide (q.2.val<q.1.allPairs)=true}
    let z(i:I):PairKey:=⟨i.val.1,⟨i.val.2.val,of_decide_eq_true i.property⟩⟩
    have start:Prints (s∘Subtype.val) (pairSrc∘z):=(copy s).reindex Subtype.val
    have join:Num pairSrc (fun v:PairKey=>if column_ then (pairAt v).1.val else (oddRow v b).val):=by
      cases column_;exact odd_label b;exact pairColumn
    apply (start.then_ (join.reindex z)).congr
    intro i
    have ok : i.val.2.val < i.val.1.allPairs:=of_decide_eq_true i.property
    simp only [Function.comp_apply,unitLabel,dif_pos ok]
    cases column_ <;>rfl
  · let I:={q:Key//decide (q.2.val<q.1.allPairs)=false}
    let z(i:I):FillKey:=⟨i.val.1,⟨i.val.2.val-i.val.1.allPairs,by
      have p:i.val.2.val < i.val.1.allPairs+i.val.1.allFill:=i.val.2.isLt
      have h:=of_decide_eq_false i.property;omega⟩⟩
    have start:Prints (s∘Subtype.val) (fillKey∘z):=
      (read.first.both (Capped.totalize (minus read.second.computes bound.computes))).reindex Subtype.val
    have join:Num fillKey (fun v:FillKey=>if column_ then (firstFill v).1.val else (secondFill v).1.val):=by
      cases column_;exact residualRow;exact residualColumn
    apply (start.then_ (join.reindex z)).congr
    intro i
    have no : ¬i.val.2.val < i.val.1.allPairs:=of_decide_eq_false i.property
    simp only [Function.comp_apply,unitLabel,dif_neg no]
    cases column_ <;>rfl
end Paper7.OrdinaryMenuPublic.FillFiles.Data
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.label_file
