import Paper7.DNNFOriginalBitRows
import Mathlib.Data.List.FinRange

/-! A physical circuit constructs all rows of an original bag at once.
Both constants are shared. The d assignment bits are obtained from the
public table address, while every source name and literal sign is a data pin. -/
namespace Paper7.DNNF.OrdinaryTree.BitRows
open WordSimulation WordSimulation.Arithmetic DefinitionalCNF

abbrev Feed (I : Type) := I ⊕ (Unit ⊕ Unit)

def rowCells {I : Type} {a d : ℕ} (keys : Fin d → Fin a → I) (r : Fin (2^d)) :
    List (Cell (Feed I) a) :=
  List.ofFn (fun i => ⟨Sum.inl ∘ keys i,.inr (if r.val.testBit i.val then .inr () else .inl ())⟩)

def raised {I : Type} {a : ℕ} (l : Signed I a) : Signed (Feed I) a :=
  ⟨Sum.inl ∘ l.key,.inl l.polarity⟩

def allRows {I : Type} {a d : ℕ} (keys : Fin d → Fin a → I) (f : List (List (Signed I a))) :
    Block I (Fin (2^d)) :=
  (Block.fork (.constant false) (.constant true)).thread
    (Block.vector (2^d) (fun r => formula (rowCells keys r) (f.map (List.map raised))))

def feeds {I : Type} (v : I→Bool) : Feed I→Bool := Sum.elim v (Sum.elim (fun _ => false) (fun _ => true))

def indexedValue {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Fin a → I) (r : Fin (2^d))
    (k : BitVec a) := (List.finRange d).any (fun i => decide (k = keyValue v (keys i)) && r.val.testBit i.val)

theorem row_assignment {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Fin a → I) (r : Fin (2^d)) :
    valuation (feeds v) (rowCells keys r) = indexedValue v keys r := by
  funext k
  simp only [valuation,rowCells,List.ofFn_eq_map,List.any_map,indexedValue]
  apply congrArg ((List.finRange d).any)
  funext i
  cases h : r.val.testBit i.val <;> simp [Function.comp_def,feeds,h,keyValue]

theorem allRows_correct {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Fin a → I)
    (f : List (List (Signed I a))) (r : Fin (2^d)) :
    (allRows keys f).run v r = true ↔ Holds (f.map (List.map (actual v))) (indexedValue v keys r) := by
  change (Block.vector _ _).run (feeds v) r = true ↔ _
  rw [Block.run_vector,formula_correct,row_assignment]
  have lift : List.map (actual (feeds v)) ∘ List.map (raised (I := I) (a := a)) = List.map (actual v) := by
    funext l
    rw [Function.comp_apply,List.map_map]
    rfl
  rw [List.map_map,lift]

theorem allRows_cost {I : Type} {a d : ℕ} (keys : Fin d → Fin a → I)
    (f : List (List (Signed I a))) :
    (allRows keys f).gates = 2+2^d*(literals f*(d*(2*a+3)+3)+2*f.length+1) := by
  simp only [allRows,Block.gates_thread,Block.gates,Block.gates_vector,formula_cost,rowCells,List.length_ofFn,
    List.length_map]
  have same : literals (f.map (List.map (raised (I := I)))) = literals f := by
    simp [literals,List.map_map,Function.comp_def]
  rw [same]
  simp

theorem indexed_agrees {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Fin a → I)
    (r : Fin (2^d)) (distinct : Function.Injective (fun i => keyValue v (keys i))) (i : Fin d) :
    indexedValue v keys r (keyValue v (keys i)) = r.val.testBit i.val := by
  apply Bool.eq_iff_iff.mpr
  simp only [indexedValue,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,eq,hit⟩
    exact (distinct eq) ▸ hit
  · intro h
    exact ⟨i,rfl,h⟩

/-- The circuit output for a bag equals the original conjunction on every
extension agreeing with the named row. -/
theorem allRows_source {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Fin a → I)
    (f : List (List (Signed I a))) (r : Fin (2^d)) (z : BitVec a → Bool)
    (distinct : Function.Injective (fun i => keyValue v (keys i)))
    (agrees : ∀ i,z (keyValue v (keys i)) = r.val.testBit i.val)
    (covers : ∀ l∈f,∀ t∈l,∃ i,keyValue v (keys i)=keyValue v t.key) :
    (allRows keys f).run v r = true ↔ Holds (f.map (List.map (actual v))) z := by
  rw [allRows_correct]
  apply forall_congr'
  intro row
  apply forall_congr'
  intro mem
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  change (l.map (actual v)).any _ = true ↔ (l.map (actual v)).any _ = true
  simp only [List.any_map,List.any_eq_true]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  obtain ⟨i,hi⟩ := covers l hl t ht
  simp only [Function.comp_apply,literalValue,actual,←hi,indexed_agrees v keys r distinct,agrees]

end Paper7.DNNF.OrdinaryTree.BitRows
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.allRows_source
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.allRows_cost
