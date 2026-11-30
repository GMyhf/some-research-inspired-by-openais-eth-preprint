import Paper7.DNNFOriginalPublicBagOrdinal

/-! A presence flag and the literal's actual digits determine whether
one sorted bank slot witnesses membership. Two real write rows per
digit compute the conjunction; all source fields are preserved. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open WordSimulation WordSimulation.MultiTape Interpreter BagScan

def digits (x y t : ℕ) : List Row:=
  [Compare.gate x y (t+1) (· == ·),Compare.gate t (t+1) t (· && ·)]

def matchRows (x flag t : ℕ) : ℕ→List Row
  | 0=>[Compare.gate flag flag t (fun b _=>b)]
  | n+1=>matchRows x flag t n++digits (x+n) (flag+1+n) t

theorem match_above (x f t n : ℕ) : Flat.Above t (matchRows x f t n):=by
  induction n with
  | zero=>intro r h;obtain rfl:=List.mem_singleton.mp h;exact le_rfl
  | succ n ih=>
    intro r h
    rcases List.mem_append.mp h with l|r'
    · exact ih r l
    · simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at r'
      rcases r' with rfl|rfl <;> simp [Compare.gate]

theorem digit_value (m : ℤ→Bool) (x y t : ℕ) :
    rows 0 m (digits x y t) t=(m t && (m x==m y)):=by
  simp [digits,Compare.gate,rows,writeRow,Function.update_apply,Flat.mask_value]

theorem exact_match (m : ℤ→Bool) (x flag t a : ℕ) (hx : x+a≤t) (hf : flag+1+a≤t) :
    rows 0 m (matchRows x flag t a) t=(m flag && decide (∀j : Fin a,m (x+j.val:ℕ)=m (flag+1+j.val:ℕ))):=by
  induction a with
  | zero=>simp [matchRows,Compare.gate,rows,writeRow,Flat.mask_value,Function.update_apply]
  | succ a ih=>
    have X:=Flat.unchanged m t (matchRows x flag t a) (match_above x flag t a) (x+a) (by omega)
    have Y:=Flat.unchanged m t (matchRows x flag t a) (match_above x flag t a) (flag+1+a) (by omega)
    rw [matchRows,Flat.rows_append,digit_value,X,Y,ih (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨⟨on_,low⟩,last⟩
      exact ⟨on_,fun i=>Fin.lastCases last (fun j=>low j) i⟩
    · rintro ⟨on_,all_⟩
      exact ⟨⟨on_,fun j=>all_ j.castSucc⟩,all_ (Fin.last a)⟩

theorem match_count (x f t a : ℕ) : (matchRows x f t a).length=2*a+1:=by
  induction a with | zero=>rfl | succ a ih=>simp [matchRows,digits,ih];omega

theorem match_inside (x f t a : ℕ) (hx : x+a≤t) (hf : f+1+a≤t) : Flat.Inside (t+2) (matchRows x f t a):=by
  induction a with
  | zero=>intro r h;obtain rfl:=List.mem_singleton.mp h;change f<t+2 ∧ f<t+2 ∧ t<t+2;omega
  | succ a ih=>
    intro r h;rcases List.mem_append.mp h with old|new_
    · exact ih (by omega) (by omega) r old
    · simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at new_
      rcases new_ with rfl|rfl <;> dsimp [Compare.gate] <;> omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.exact_match
