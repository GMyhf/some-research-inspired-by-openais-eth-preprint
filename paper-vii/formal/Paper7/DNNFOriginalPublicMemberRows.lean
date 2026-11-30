import Paper7.DNNFOriginalPublicSlotEquality

/-! Whole-bag literal membership. An OR accumulator consumes all real
sorted slots inspected from the original tape, using three scratch cells.
The empty-width bag and absent-slot flag use the same program. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open WordSimulation WordSimulation.MultiTape Interpreter BagScan

def observed (m : ℤ→Bool) (x f a : ℕ):=m f && decide (∀j : Fin a,m (x+j.val:ℕ)=m (f+1+j.val:ℕ))
def remember (t : ℕ):=Compare.gate t (t+1) t (· || ·)
def memberRows (x b t a : ℕ) : ℕ→List Row
  | 0=>[Compare.gate t t t (fun _ _=>false)]
  | w+1=>memberRows x b t a w++(matchRows x (location b a w) (t+1) a++[remember t])

theorem member_above (x b t a w : ℕ) : Flat.Above t (memberRows x b t a w):=by
  induction w with
  | zero=>intro r h;obtain rfl:=List.mem_singleton.mp h;exact le_rfl
  | succ w ih=>
    intro r h;rcases List.mem_append.mp h with old|new_
    · exact ih r old
    · rcases List.mem_append.mp new_ with gates|last
      · exact (Nat.le_succ _).trans (match_above _ _ _ _ r gates)
      · obtain rfl:=List.mem_singleton.mp last;exact le_rfl

theorem remembered (m : ℤ→Bool) (t : ℕ) : rows 0 m [remember t] t=(m t || m (t+1:ℕ)):=by
  simp [remember,Compare.gate,rows,writeRow,Flat.mask_value,Function.update_apply]

theorem member_value (m : ℤ→Bool) (x b t a w : ℕ) (hx : x+a≤t)
    (hf : ∀j<w,location b a j+1+a≤t) :
    rows 0 m (memberRows x b t a w) t=(List.range w).any (fun j=>observed m x (location b a j) a):=by
  induction w with
  | zero=>simp [memberRows,Compare.gate,rows,writeRow,Flat.mask_value,Function.update_apply]
  | succ w ih=>
    let f:=location b a w
    let gs:=memberRows x b t a w
    let S:=rows 0 m gs
    have field : f+1+a≤t:=hf w (Nat.lt_succ_self w)
    have base : S f=m f:=Flat.unchanged m t gs (member_above x b t a w) f (by omega)
    have inp (j : Fin a) : S (x+j.val:ℕ)=m (x+j.val:ℕ):=
      Flat.unchanged m t gs (member_above x b t a w) _ (by have:=j.isLt;omega)
    have bit (j : Fin a) : S (f+1+j.val:ℕ)=m (f+1+j.val:ℕ):=
      Flat.unchanged m t gs (member_above x b t a w) _ (by have:=j.isLt;omega)
    have old : rows 0 S (matchRows x f (t+1) a) t=S t:=
      Flat.unchanged S (t+1) _ (match_above x f (t+1) a) t (by omega)
    have new_:=exact_match S x f (t+1) a (by omega) (by omega)
    simp only [base,inp,bit] at new_
    have earlier : S t=(List.range w).any (fun j=>observed m x (location b a j) a):=
      ih (fun j p=>hf j (Nat.lt_trans p (Nat.lt_succ_self w)))
    rw [memberRows,Flat.rows_append,Flat.rows_append,remembered]
    change (rows 0 S (matchRows x f (t+1) a) t || rows 0 S (matchRows x f (t+1) a) (t+1:ℕ))=_
    rw [old,new_,earlier,List.range_succ,List.any_append];simp [observed,f]

theorem member_count (x b t a w : ℕ) : (memberRows x b t a w).length=1+w*(2*a+2):=by
  induction w with
  | zero=>simp [memberRows]
  | succ w ih=>simp [memberRows,ih,match_count,Nat.succ_mul];omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.member_value
