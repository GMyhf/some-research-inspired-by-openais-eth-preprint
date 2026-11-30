import Paper7.DNNFOriginalPublicAbsoluteStack

/-! Before row i is consumed, the first two stack entries are its
candidate child addresses. For actual well-formed layouts these
entries agree with the source compiler's ordered child selection. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute
open OrdinarySource BitRows

def history (f : ℕ→Arity):ℕ→List ℕ | 0=>[] | i+1=>push (f i) i (history f i)
def read (as_ : List Arity) (i : ℕ):=as_[i]?.getD .atom
def lane (f : ℕ→Arity) (t h j : ℕ):=decide ((history f t)[h]?=some j)

theorem height (f : ℕ→Arity) (i : ℕ):(history f i).length≤ i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>simp only [history,push,List.length_cons,List.length_drop];omega

theorem next_lane (f : ℕ→Arity) (t h j : ℕ):
    lane f (t+1) h j=if h=0 then decide (t=j) else lane f t (pop (f t)+(h-1)) j:=by
  cases h <;> simp [lane,history,push,List.getElem?_drop]

theorem no_lane (f : ℕ→Arity) (t h j : ℕ) (miss:t≤h):lane f t h j=false:=by
  rw [lane,List.getElem?_eq_none ((height f t).trans miss)]
  rfl

theorem symbol_at (xs : List Arity) (i : ℕ) (inside:i<xs.length):read xs i=xs[i]:=by
  simp [read,inside]

theorem observed (xs : List Arity) (f : ℕ→Arity) (base t : ℕ) (inside:t<xs.length)
    (input_:∀j<xs.length,f (base+j)=read xs j):
    (survey xs base (history f base)).1[t]?=some (peek (f (base+t)) (history f (base+t))):=by
  induction xs generalizing base t with
  | nil=>simp at inside
  | cons a xs ih=>
    have first:f base=a:=by simpa only [Nat.add_zero,read,List.getElem?_cons_zero,Option.getD_some] using input_ 0 (by simp)
    cases t with
    | zero=>simp only [survey,List.getElem?_cons_zero,Nat.add_zero,first]
    | succ t=>
      have rest:∀j<xs.length,f (base+1+j)=read xs j:=by
        intro j hj
        have h:=input_ (j+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hj)
        simpa only [read,List.getElem?_cons_succ,show base+1+j=base+(j+1) from by omega] using h
      simp only [survey,List.getElem?_cons_succ,←first]
      change (survey xs (base+1) (history f (base+1))).1[t]?=_
      simpa only [show base+1+t=base+(t+1) from by omega] using ih (base+1) t (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside) rest

theorem at_addresses (ps : List Link) (base t : ℕ):(addresses base ps)[t]?=ps[t]?.map (address (base+t)):=by
  induction ps generalizing base t with
  | nil=>simp [addresses]
  | cons p ps ih=>cases t with
    | zero=>simp [addresses]
    | succ t=>simp only [addresses,List.getElem?_cons_succ,ih,show base+1+t=base+(t+1) from by omega]

theorem source_child (T : Layout) (i : Fin T.count) (b : Bool):
    let f:=read (encoded T)
    getSide (peek (f i.val) (history f i.val)) b=((T.atIndex i.val).delta b).map (i.val-·):=by
  let f:=read (encoded T)
  have bound:i.val<(encoded T).length:=(encoded_length T).symm ▸ i.isLt
  have h:=observed (encoded T) f 0 i.val bound (fun _ _=>by rw [Nat.zero_add])
  simp only [Nat.zero_add] at h
  change (survey (encoded T) 0 []).1[i.val]?=some (peek (f i.val) (history f i.val)) at h
  rw [surveyed,at_addresses] at h
  have within:i.val<(offsets T).length:=(offsets_length T).symm ▸ i.isLt
  rw [List.getElem?_eq_getElem within,Option.map_some,Nat.zero_add] at h
  change getSide (peek (f i.val) (history f i.val)) b=_
  rw [←Option.some.inj h,←indexed T i.val i.isLt b]
  cases b <;> rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.source_child
