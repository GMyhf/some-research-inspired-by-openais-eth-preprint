import Paper7.DNNFOriginalPublicCellHardware

/-! Instantiate the complete twenty-tape sorter cell on two real fields
of the same original source. The leading tree token supplies the option
presence bit on both inputs, including for zero-width names. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open WordSimulation WordSimulation.MultiTape OrdinarySource OrdinaryFile.Writer DefinitionalCNF BitStream

def NameField.name (s : Shape V) (F : CNF V) : NameField s F→V
  | .bag _ _ v _=>v | .literal r i=>((F.get r).get i).1

theorem NameField.data {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (h : NameField s F) (j : Fin (addressWidth m)) :
    sourcePins s F (h.pins _ j)=(h.name s F).val.testBit j.val := by
  cases h with
  | bag path i v hit=>simp [NameField.pins,NameField.name,sourcePins,hit,addressBits]
  | literal r i=>simp [NameField.pins,NameField.name,sourcePins,addressBits]

theorem first_token {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) :
    let src:=(sourceCodec (address m)).bits (s,F)
    0<src.length ∧ input src 0=true := by
  dsimp only
  rw [←actual_file]
  cases s <;> simp [cells,nodes,view,input,Flat.external]

theorem Cell.Hardware.original_names {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (left right : NameField s F) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let L:=src.length
    let names:=splitCell (Equiv.refl (Fin m)) (some (left.name s F)) (some (right.name s F))
    ∃x y,x+a≤L ∧ y+a≤L ∧ ∃v,v≤runtime L a ∧
      let R:=MultiTape.run machine (initial_ x y 0 0 L a (input src)) v
      (∀q : PairPort a,R.tape 18 (Cell.result L q) 0=
        Sum.elim (SparseOrder.pins (Equiv.refl _) names.1) (SparseOrder.pins (Equiv.refl _) names.2) q) ∧
          machine.table[MultiTape.code (MultiTape.read R)]=none := by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let L:=src.length
  let e:=Equiv.refl (Fin m)
  obtain ⟨positive,mark⟩:=first_token s F
  obtain ⟨x,hx,l,_⟩:=left.located s F
  obtain ⟨y,hy,r,_⟩:=right.located s F
  obtain ⟨v,hv,bits,stop⟩:=all_bits (input src) x y 0 0 L a hx hy positive positive
  have actual : Cell.inputs (a := a) (input src) x y 0 0=Sum.elim (SparseOrder.pins e (some (left.name s F))) (SparseOrder.pins e (some (right.name s F))):=by
    funext q
    rcases q with (_|j)|(_|j)
    · exact mark
    · exact (l j).trans (left.data s F j)
    · exact mark
    · exact (r j).trans (right.data s F j)
  rw [actual,splitBlock_correct] at bits
  exact ⟨x,y,hx,hy,v,hv,bits,stop⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware.original_names
