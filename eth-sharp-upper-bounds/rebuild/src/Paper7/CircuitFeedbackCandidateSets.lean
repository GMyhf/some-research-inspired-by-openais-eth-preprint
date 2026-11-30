import Paper7.CircuitFeedbackPivotBits
import Paper7.CircuitFeedbackWidths

namespace Paper7.CircuitBlocks.Feedback.Successor
open Boundary Boundary.Source CircuitLanguages.Relativized

theorem zero_word (xs:List Bool) (zero:xs.count true=0):xs=List.replicate xs.length false:=by
  induction xs with
  | nil=>rfl
  | cons b bs ih=>cases b with
    | false=>simp only [List.count_cons_of_ne Bool.false_ne_true] at zero;rw [List.length_cons,List.replicate_succ];exact congrArg (false::·) (ih zero)
    | true=>simp at zero

theorem word_iff (n k:ℕ) (xs:List Bool):xs∈order n k↔xs.length=n ∧ xs.count true≤k:=by
  induction n generalizing k xs with
  | zero=>cases xs <;>simp [order]
  | succ n ih=>
    cases k with
    | zero=>
      rw [order,List.mem_singleton]
      constructor
      · rintro rfl;simp [List.count_replicate]
      · rintro ⟨len,h⟩;exact (zero_word xs (by omega)).trans (congrArg (List.replicate · false) len)
    | succ k=>
      cases xs with
      | nil=>simp [order]
      | cons b bs=>cases b with
        | false=>simp [order,ih]
        | true=>simp [order,ih]

theorem last_count (xs:List Bool):CompactRank.count (bit xs) xs.length=xs.count true:=by
  induction xs with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.length_cons,count_cons,ih];cases b <;> simp [Nat.add_comm]

def data (X:Cut w g):List Bool:=List.ofFn (fun i:Fin (w+g)=>X (unrank i))
theorem data_length (X:Cut w g):(data X).length=w+g:=List.length_ofFn
theorem data_bit (X:Cut w g) (s:Signal w g):bit (data X) (addr s)=X s:=by
  have bound:addr s<(data X).length:=(addr_lt s).trans_eq (data_length X).symm
  rw [bit,List.getElem?_eq_getElem bound,Option.getD_some]
  simp only [data,List.getElem_ofFn,unrank_addr]

def subset_ (w g:ℕ) (xs:List Bool):Finset (Signal w g):=Finset.univ.filter (fun s=>bit xs (addr s)=true)
theorem subset_bit (xs:List Bool) (s:Signal w g):mask (subset_ w g xs) s=bit xs (addr s):=by
  simp [mask,subset_]
theorem as_set (S:Finset (Signal w g)):subset_ w g (data (mask S))=S:=by
  ext s;simp [subset_,data_bit,mask]
theorem recover (xs:List Bool) (len:xs.length=w+g):data (mask (subset_ w g xs))=xs:=by
  apply List.ext_getElem (by rw [data_length,len]);intro i hi hj
  have in_:i<w+g:=hj.trans_eq len
  let s:=unrank (w:=w) (g:=g) ⟨i,in_⟩
  have eq:addr s=i:=addr_unrank ..
  have read_:=data_bit (mask (subset_ w g xs)) s
  rw [subset_bit,eq] at read_
  simpa only [bit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using read_

def cellEquiv (X:Cut w g):{s:Signal w g//X s=true}≃{j:Fin (w+g)//bit (data X) j.val=true} where
  toFun s:=⟨⟨addr s.val,addr_lt s.val⟩,(data_bit X s.val).trans s.property⟩
  invFun j:=⟨unrank j.val,by have a:=data_bit X (unrank j.val);rw [addr_unrank] at a;exact a.symm.trans j.property⟩
  left_inv s:=Subtype.ext (unrank_addr s.val)
  right_inv i:=Subtype.ext (Fin.ext (addr_unrank i.val))

theorem data_count (S:Finset (Signal w g)):(data (mask S)).count true=S.card:=by
  have e: {s:Signal w g//mask S s=true}≃Fin (CompactRank.count (bit (data (mask S))) (w+g)):=(cellEquiv (mask S)).trans (Ordinal.numbering _ _)
  have eq:=Fintype.card_congr e
  simp only [Fintype.card_fin,←data_length (mask S),last_count] at eq
  rw [←eq,Fintype.card_subtype];congr 1;ext s;simp [mask]

theorem candidate_iff (S:Finset (Signal w g)) (k:ℕ):data (mask S)∈order (w+g) k ↔ S.card≤k:=by
  simp only [word_iff,data_length,data_count,true_and]

end Paper7.CircuitBlocks.Feedback.Successor
#print axioms Paper7.CircuitBlocks.Feedback.Successor.candidate_iff
#print axioms Paper7.CircuitBlocks.Feedback.Successor.recover

