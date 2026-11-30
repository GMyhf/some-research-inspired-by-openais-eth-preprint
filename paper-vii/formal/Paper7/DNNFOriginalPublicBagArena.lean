import Paper7.DNNFOriginalPublicBagDirectory

/-! Distinct bag banks occupy disjoint physical intervals. Later work
preserves both previously reported listings and the original source. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter BagScan

def localRows (slot a w : ℕ) (e : Entry):=sortRows slot (location slot a w) (Hardware.arena slot a w) a w e.count e.first
def allRows (slot a w : ℕ) : List Entry→List Row
  | []=>[]
  | e::rest=>localRows slot a w e++allRows (next slot a w) a w rest

def after (slot a w n : ℕ):=slot+n*stepSize a w

theorem after_next (slot a w n : ℕ) : after (next slot a w) a w n=after slot a w (n+1):=by
  simp only [after,next,Nat.succ_mul];omega

theorem series_rows (slot a w : ℕ) (xs ys : List Entry) :
    allRows slot a w (xs++ys)=allRows slot a w xs++allRows (after slot a w xs.length) a w ys:=by
  induction xs generalizing slot with
  | nil=>simp [allRows,after]
  | cons x xs ih=>simp only [List.cons_append,allRows,ih,List.length_cons,List.append_assoc,after_next]

theorem room (slot a w : ℕ) : location slot a w+a+1≤Hardware.arena slot a w:=by simp [Hardware.arena,location,Nat.succ_mul,Nat.add_assoc]

theorem stable (m : ℤ→Bool) (slot a w : ℕ) (es : List Entry) (i : ℕ) (low : i<slot) :
    rows 0 m (allRows slot a w es) i=m i:=by
  induction es generalizing slot m with
  | nil=>rfl
  | cons e xs ih=>
    rw [allRows,Flat.rows_append,ih (rows 0 m (localRows slot a w e)) (next slot a w) (low.trans_le (Nat.le_add_right _ _))]
    exact sort_low m slot _ _ a w e.count e.first le_rfl (room ..) i low

theorem local_bounds (slot a w : ℕ) (e : Entry) (fit : location e.first a e.count≤slot) : Flat.Inside (next slot a w) (localRows slot a w e):=by
  rw [←ceiling_next]
  exact inside e.first slot _ _ a w e.count fit le_rfl (room ..)

theorem all_bounds (L slot a w : ℕ) (begin_ : L≤slot) (es : List Entry) (fields : ∀e∈es,location e.first a e.count≤L) :
    Flat.Inside (after slot a w es.length) (allRows slot a w es):=by
  induction es generalizing slot with
  | nil=>simp [Flat.Inside,allRows]
  | cons e es ih=>
    have c : Flat.Inside (next slot a w) (localRows slot a w e):=local_bounds slot a w e ((fields e List.mem_cons_self).trans begin_)
    have nextBound : next slot a w≤after slot a w (e::es).length:=by rw [List.length_cons,←after_next];exact Nat.le_add_right _ _
    intro row h
    rcases List.mem_append.mp h with head|rest
    · exact Flat.extend_inside nextBound c row head
    · rw [List.length_cons,←after_next]
      exact ih (next slot a w) (begin_.trans (Nat.le_add_right _ _)) (fun z hz=>fields z (List.mem_cons_of_mem _ hz)) row rest

theorem upper_unchanged (m : ℤ→Bool) (B : ℕ) (rs : List Row) (bounds : Flat.Inside B rs) (z : ℕ) (high : B≤z) :
    rows 0 m rs z=m z := by
  induction rs generalizing m with
  | nil=>rfl
  | cons r rs ih=>
    have head:=bounds r List.mem_cons_self
    change rows 0 (writeRow 0 m r) rs z=_
    rw [ih (writeRow 0 m r) (fun q h=>bounds q (List.mem_cons_of_mem _ h))]
    exact Flat.other_write m r z (by omega)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.all_bounds
