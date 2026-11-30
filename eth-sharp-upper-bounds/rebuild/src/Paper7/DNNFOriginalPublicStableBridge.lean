import Paper7.DNNFOriginalPublicStableBank
import Paper7.DNNFOriginalBridgeRecords

/-! The two generated stable difference passes give exactly the names
forgotten by the original normalizer and every canonical partial bag.
The first compact bank is retained as the forget-label bank. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream SourceTape SourceTape.BagSource BagScan
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Origins.Operand Interpreter OrdinaryFile.Writer

theorem read_take (old : ℤ→Bool) (b w h : ℕ) (ys : List (Fin m)) (room:h≤w) (data : BankAt old b w ys):
    BankAt old b h (ys.take h):=by
  intro i hi j hj
  simpa only [packed,List.getElem?_take_of_lt hi] using data i (hi.trans_le room) j hj

def bridge (X Y b w a h : Term d):=
  Family.seq (program X Y b w a w) (program X (outputTerm b w a) (endTerm b w a) w a h)

theorem final_row (b w a : Term d) (v : Fin d→ℕ) (h : ℕ) (hle:h≤w.eval v) :
    location ((outputTerm b w a).eval v) (a.eval v) h≤(endTerm b w a).eval v:=by
  obtain ⟨E,O⟩:=bounds b w a v
  unfold location;rw [E,O,Nat.succ_mul]
  have cap:=Nat.mul_le_mul_right (a.eval v+1) hle;omega

theorem listing_filter (C : Finset (Fin m)) (ys : List (Fin m)) :
    (Coordinates.listing (Equiv.refl (Fin m)) C).values.filter (fun x=>decide (x∉ys))=
      (Coordinates.listing (Equiv.refl _) (C\ys.toFinset)).values:=by
  simpa only [List.mem_toFinset] using ordered (Equiv.refl _) C ys.toFinset

theorem normalized (X Y b w a h : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (C P : Finset (Fin m))
    (width:a.eval v=addressWidth m) (upto:h.eval v≤w.eval v) (child:C.card≤w.eval v) (parent:P.card≤w.eval v)
    (oldX:BankAt old (X.eval v) (w.eval v) (Coordinates.listing (Equiv.refl _) C).values)
    (oldY:BankAt old (Y.eval v) (w.eval v) (Coordinates.listing (Equiv.refl _) P).values)
    (low:location (X.eval v) (a.eval v) (w.eval v)≤b.eval v) (high:location (Y.eval v) (a.eval v) (w.eval v)≤b.eval v):
    let D:=diffNames (Equiv.refl _) C P
    let remain_:=(Coordinates.listing (Equiv.refl _) (C\(D.take (h.eval v)).toFinset)).values
    let out:=rows 0 old ((bridge X Y b w a h).rows v)
    BankAt out ((outputTerm b w a).eval v) (w.eval v) D ∧
      BankAt out ((outputTerm (endTerm b w a) w a).eval v) (w.eval v) remain_ ∧ agree (b.eval v) out old:=by
  let cx:=(Coordinates.listing (Equiv.refl (Fin m)) C).values
  let py:=(Coordinates.listing (Equiv.refl (Fin m)) P).values
  let D:=diffNames (Equiv.refl (Fin m)) C P
  let mid:=rows 0 old ((program X Y b w a w).rows v)
  let dc:=outputTerm b w a
  let fresh:=endTerm b w a
  have cfit:cx.length≤w.eval v:=Coordinates.list_length _ C ▸ child
  have pfit:py.length≤w.eval v:=Coordinates.list_length _ P ▸ parent
  obtain ⟨result_,prefix_⟩:=filtered X Y b w a w v old cx py width cfit pfit oldX oldY low high
  have eq_:cx.filter (fun x=>decide (x∉py))=D:=by
    have known:=listing_filter C py
    rw [show py.toFinset=P from Coordinates.list_finset _ P] at known;exact known
  rw [eq_] at result_
  have diff:BankAt mid (dc.eval v) (w.eval v) D:=result_
  have input_:BankAt mid (X.eval v) (w.eval v) cx:=transfer cx old mid _ _ _ (width ▸ low) (fun k hk=>(prefix_ k hk).symm) oldX
  have grows:b.eval v≤fresh.eval v:=by dsimp [fresh];rw [(bounds b w a v).1];exact Nat.le_add_right ..
  have extent:=final_row b w a v (h.eval v) upto
  have cap:=final_row b w a v (w.eval v) le_rfl
  have small:(D.take (h.eval v)).length≤h.eval v:=List.length_take_le ..
  obtain ⟨result2,stable⟩:=filtered X dc fresh w a h v mid cx (D.take (h.eval v)) width cfit small input_
    (read_take mid _ _ _ D upto diff) (low.trans grows) extent
  rw [listing_filter C (D.take (h.eval v))] at result2
  dsimp only
  change BankAt (rows 0 old (((program X Y b w a w).rows v)++((program X dc fresh w a h).rows v))) _ _ _ ∧ _
  simp only [bridge,Family.rows,Flat.rows_append]
  refine ⟨transfer D mid _ _ _ _ (width ▸ cap) (fun k hk=>(stable k hk).symm) diff,result2,?_⟩
  intro k hk;exact (stable k (hk.trans_le grows)).trans (prefix_ k hk)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.normalized
