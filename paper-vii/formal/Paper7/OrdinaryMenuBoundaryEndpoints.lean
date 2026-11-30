import Paper7.OrdinaryMenuBoundarySlotFile

/-! The row, column and literal sign of each physical positive-layout
seat. Old indices refer to the declared variable and the actual
within-clause literal. Each appended unit keeps both of its real ends. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Endpoints
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open LiteralFiles SourceSeats SourceFormula CNFCloning OrdinaryMenuCore.Padded
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev rowOrder (p : Formula) :=
  (NamedD.nodes p.F (Order.fin p.n)).sum ((data_ p).added.prod Order.bool)
abbrev colOrder (p : Formula) := (places p).sum (data_ p).added
abbrev name (v : Edge) := (WireHeight.names copies_ v.1).name v.2
def rowID (v : Edge) := (rowOrder v.1).name.symm (Sum.map (sideOwner v.1.F) id (name v))
def colID (v : Edge) := (colOrder v.1).name.symm (Sum.map Prod.fst Prod.fst (name v))
def bit (p : Formula) : OrdinaryMenu.E (sideOwner p.F) (rows p) (cols p) (copies_ p)→Bool
  | .inl (w,_) => p.F[w.1][w.2].2
  | .inr _ => true
def leftNumber (v : Edge) := if yes:v.2.val<M0 v.1 then (LiteralFiles.left v.1 ⟨_,yes⟩).val
  else s0 v.1+(v.2.val-M0 v.1)
def sourceSign (v : Edge) := if yes:v.2.val<M0 v.1 then
  (literal (lookupLit ⟨v.1,⟨_,yes⟩⟩)).value.2 else true

theorem original (p : Formula) (j : Fin (M0 p)) :
    let v : Edge:=⟨p,j.castAdd (WireHeight.suffix copies_ p)⟩
    (rowID v).val=(LiteralFiles.left p j).val ∧ (colID v).val=j.val/2 ∧
      bit p (name v)=(literal (lookupLit ⟨p,j⟩)).value.2 := by
  dsimp only
  simp only [rowID,colID,name,WireHeight.name_old,Sum.map_inl]
  refine ⟨congrArg Fin.val (node_name p _),?_,rfl⟩
  exact congrArg Fin.val (right_ ⟨p,j⟩)

theorem fresh (p : Formula) (j : Fin (WireHeight.suffix copies_ p)) :
    let v : Edge:=⟨p,Fin.natAdd (M0 p) j⟩
    (rowID v).val=s0 p+j.val ∧ (colID v).val=length_ p+j.val/2 ∧ bit p (name v)=true := by
  dsimp only
  simp only [rowID,colID,name,WireHeight.name_fresh,Sum.map_inr]
  refine ⟨?_,?_,rfl⟩
  · apply congrArg (s0 p+·)
    exact congrArg Fin.val (((data_ p).added.prod Order.bool).name.symm_apply_apply j)
  · apply congrArg (length_ p+·)
    exact congrArg Fin.val ((data_ p).added.name.symm_apply_apply _)

theorem address (v : Edge) : (rowID v).val=leftNumber v ∧ (colID v).val=v.2.val/2 ∧ bit v.1 (name v)=sourceSign v := by
  obtain ⟨p,i⟩ := v
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective (show Fin (M0 p+WireHeight.suffix copies_ p) from i)
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left]
    exact (by simpa only [leftNumber,sourceSign,Fin.coe_castAdd,dif_pos j.isLt] using original p j)
  | inr j =>
    rw [finSumFinEquiv_apply_right]
    have no : ¬(Fin.natAdd (M0 p) j).val<M0 p := by change ¬M0 p+j.val<M0 p;omega
    have offset : (Fin.natAdd (M0 p) j).val-M0 p=j.val := by change M0 p+j.val-M0 p=_;omega
    have half_ : (Fin.natAdd (M0 p) j).val/2=length_ p+j.val/2 := by
      change (length_ p*2+j.val)/2=_
      omega
    simpa only [leftNumber,sourceSign,dif_neg no,offset,half_] using fresh p j

theorem left_file : Num wireFile (fun v=>(rowID v).val) := by
  let read := copy wireFile
  let old_ := read.first.then_ (LiteralFiles.wires_.reindex Sigma.fst)
  have test := Capped.totalize (lt_ read.second.computes old_.computes)
  apply chooseOn wireFile _ (fun v:Edge=>decide (v.2.val<M0 v.1)) test
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=true}
    let at_ (q:I) : End := ⟨q.val.1,⟨q.val.2.val,of_decide_eq_true q.property⟩⟩
    have req : Prints (wireFile∘Subtype.val) (half∘at_) := read.reindex Subtype.val
    exact (req.then_ (leftName.reindex at_)).congr (fun q=>congrArg tally
      ((address q.val).1.trans (dif_pos (of_decide_eq_true q.property))).symm)
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=false}
    have count_ := read.first.then_ (old_size.reindex Sigma.fst)
    apply ((Capped.totalize (plus count_.computes (minus read.second.computes old_.computes))).reindex
      (Subtype.val:I→Edge)).congr
    intro q
    exact congrArg tally ((address q.val).1.trans (dif_neg (of_decide_eq_false q.property))).symm
theorem right_file : Num wireFile (fun v=>(colID v).val) :=
  (Capped.totalize (quot (copy wireFile).second.computes (const wireFile 2) (fun _=>by decide))).congr
    (fun v=>congrArg tally (address v).2.1.symm)
theorem sign_file : Flag wireFile (fun v=>bit v.1 (name v)) := by
  let read := copy wireFile
  have old_ := read.first.then_ (LiteralFiles.wires_.reindex Sigma.fst)
  have test := Capped.totalize (lt_ read.second.computes old_.computes)
  apply chooseOn wireFile _ (fun v:Edge=>decide (v.2.val<M0 v.1)) test
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=true}
    let at_ (q:I) : End := ⟨q.val.1,⟨q.val.2.val,of_decide_eq_true q.property⟩⟩
    have req : Prints (wireFile∘Subtype.val) (half∘at_) := read.reindex Subtype.val
    exact (req.then_ ((pointer.then_ (polarity.reindex lookupLit)).reindex at_)).congr (fun q=>
      congrArg (fun b:Bool=>[b]) ((address q.val).2.2.trans (dif_pos (of_decide_eq_true q.property))).symm)
  · let I := {v:Edge//decide (v.2.val<M0 v.1)=false}
    exact (constant (wireFile∘(Subtype.val:I→Edge)) [true]).congr (fun q=>congrArg (fun b:Bool=>[b])
      ((address q.val).2.2.trans (dif_neg (of_decide_eq_false q.property))).symm)

def placed (q : Slot) : Edge := ⟨q.p,q.rawID⟩
theorem request : Prints Slot.raw (wireFile∘placed) := (copy Slot.raw).first.both Slot.wire
theorem entries : Num Slot.raw (fun q=>(rowID (placed q)).val) ∧
    Num Slot.raw (fun q=>(colID (placed q)).val) ∧ Flag Slot.raw (fun q=>bit q.p q.drawn) := by
  refine ⟨request.then_ (left_file.reindex placed),request.then_ (right_file.reindex placed),?_⟩
  apply (request.then_ (sign_file.reindex placed)).congr
  intro q
  exact congrArg (fun v=>[bit q.p v]) (q.wireNames.name.apply_symm_apply q.drawn)

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Endpoints
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Endpoints.address
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Endpoints.entries
