import Paper7.DNNFOriginalPublicComparisonFile
import Paper7.WordMultiTapeRelativeRows

/-! Two fixed kernels implement the remaining truth functions of the
sparse sorter cell. Their block shapes do not depend on the word width. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def flags : Block (Fin 4) (Fin 3) := Block.vector 3 fun j=>
  if j=0 then Block.combine (· && ·) (.input 0) (.binary (fun y l=>!y || l) 1 2) else
  if j=1 then Block.combine (· && ·) (.binary (· && ·) 0 1) (.binary (· || ·) 2 3) else
  .binary (· || ·) 0 1

def payload : Block (Fin 4) (Fin 2) := Block.vector 2 fun j=>
  if j=0 then Block.mux 0 2 3 else Block.combine (· && ·) (.input 1) (Block.mux 0 3 2)

def flagInput {a : ℕ} (v : PairPort a→Bool) (lt gt : Bool) : Fin 4→Bool := ![v (.inl .present),v (.inr .present),lt,gt]
def digits {a : ℕ} (v : PairPort a→Bool) (best extra : Bool) (j : Fin a) : Fin 4→Bool := ![best,extra,v (.inl (.bit j)),v (.inr (.bit j))]

def pins {a : ℕ} (v : PairPort a→Bool) (lt gt : Bool) : PairPort a→Bool :=
  let f:=flags.run (flagInput v lt gt)
  fun p=>match p with
    | .inl .present=>f 2
    | .inr .present=>f 1
    | .inl (.bit j)=>(payload.run (digits v (f 0) (f 1) j)) 0
    | .inr (.bit j)=>(payload.run (digits v (f 0) (f 1) j)) 1

theorem split (v : PairPort a→Bool) :
    pins v ((rawLess a false).run v ()) ((rawLess a true).run v ())=(splitBlock a).run v := by
  rw [splitBlock_value]
  funext p
  rcases p with (_|j)|(_|j) <;> simp [pins,flags,flagInput,payload,digits,cellValue,Block.run]

theorem reversed (v : PairPort a→Bool) : (rawLess a false).run (v ∘ Sum.swap) ()=(rawLess a true).run v () := by
  unfold rawLess
  rw [Extra.compare_correct,Extra.compare_correct]
  rfl

def comparisons (x y t a : ℕ) := Compare.program x y t a++Compare.program y x (t+3) a

theorem compare_pair (m : ℤ→Bool) (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t)
    (v : PairPort a→Bool) (left : ∀j : Fin a,v (.inl (.bit j))=m (x+j.val:ℕ)) (right : ∀j : Fin a,v (.inr (.bit j))=m (y+j.val:ℕ)) :
    let h:=rows 0 m (comparisons x y t a)
    h t=(rawLess a false).run v () ∧ h (t+3:ℕ)=(rawLess a true).run v () ∧ (∀i : ℕ,i<t→h i=m i) := by
  let fst:=Compare.program x y t a
  let snd:=Compare.program y x (t+3) a
  let M:=rows 0 m fst
  have unchanged (i : ℕ) (hi : i<t) : M i=m i:=Flat.unchanged m t fst (Compare.above x y t a) i hi
  have less : M t=(rawLess a false).run v ():=Compare.source_comparison m x y t a hx hy v left right
  have greater : rows 0 M snd (t+3:ℕ)=(rawLess a true).run v ():=by
    rw [←reversed]
    apply Compare.source_comparison M y x (t+3) a (by omega) (by omega)
    · intro j;exact (right j).trans (unchanged _ (by have:=j.isLt;omega)).symm
    · intro j;exact (left j).trans (unchanged _ (by have:=j.isLt;omega)).symm
  have keep (i : ℕ) (hi : i<t+3) : rows 0 M snd i=M i:=Flat.unchanged M (t+3) snd (Compare.above y x (t+3) a) i hi
  dsimp only
  rw [comparisons,Flat.rows_append]
  exact ⟨(keep t (by omega)).trans less,greater,fun i hi=>(keep i (by omega)).trans (unchanged i hi)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.split
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.compare_pair
