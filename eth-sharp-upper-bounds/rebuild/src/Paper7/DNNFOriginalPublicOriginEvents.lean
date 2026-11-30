import Paper7.DNNFOriginalPublicNodeRecords
import Paper7.DNNFOriginalPublicNodeStack

/-! The normalized row list is the concatenation of the concrete events
at the postorder times. On source trees, every join has both a left and
a right ordinal, even when either child has just one leaf. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
open OrdinarySource BitRows

def prior (xs : List Bool) (s : State) (i : ℕ):=(xs.take i).foldl advance s
def chunks (w : ℕ) (xs : List Bool) (s : State) :=
  List.ofFn (fun i : Fin xs.length=>(step w (xs.get i) (prior xs s i.val)).1)

theorem as_chunks (w : ℕ) (xs : List Bool) (s : State) :
    (scan w xs s).1=(chunks w xs s).flatten:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [scan,ih,next_step,chunks,List.ofFn_succ,List.get_cons_zero,Fin.val_zero,
      Fin.val_succ,prior,List.take_zero,List.foldl_nil,List.take_succ_cons,List.foldl_cons,List.flatten_cons]
    rfl

def legal : List Bool→State→Prop
  | [],_=>True
  | b::bs,s=>(b=true→2≤s.stack.length) ∧ legal bs (advance s b)

theorem legal_append (xs ys : List Bool) (s : State) :
    legal (xs++ys) s ↔ legal xs s ∧ legal ys (xs.foldl advance s):=by
  induction xs generalizing s with
  | nil=>simp [legal]
  | cons x xs ih=>simp [legal,ih,and_assoc]

theorem legal_tree (s : Shape V) (start : ℕ) (stk : List ℕ) : legal (postorder s) ⟨start,stk⟩:=by
  have end_ (p : Shape V) (a : ℕ) (ss : List ℕ) :
      (postorder p).foldl advance ⟨a,ss⟩=⟨a+leaves p,a::ss⟩:=by
    rw [←last_state 0,from_postorder]
  induction s generalizing start stk with
  | bag b=>simp [postorder,legal]
  | attach l r hl hr=>
    rw [postorder,legal_append,legal_append,List.foldl_append,end_,end_]
    exact ⟨⟨hl _ _,end_ l start stk ▸ hr _ _⟩,by simp [legal]⟩

theorem good_prefix (xs : List Bool) (s : State) (good : legal xs s) (i : ℕ) : legal (xs.take i) s:=by
  have split_ : legal (xs.take i++xs.drop i) s:=by simpa using good
  exact ((legal_append ..).1 split_).1

theorem next_count (xs : List Bool) (s : State) : (xs.foldl advance s).next=s.next+xs.count false:=by
  induction xs generalizing s with
  | nil=>simp
  | cons b bs ih=>cases b <;> simp [advance,ih]; omega

theorem count_bools (xs : List Bool) : xs.count false+xs.count true=xs.length:=by
  induction xs with | nil=>rfl | cons b bs ih=>cases b <;> simp <;> omega

theorem stages_size (c : ℕ) (p : Option ℕ) (n : ℕ) (h : n≤w) : (stages c p n h).length=n:=by
  induction n with | zero=>rfl | succ n ih=>simp [stages,ih (by omega)]

theorem chunk_size (w : ℕ) (b : Bool) (s : State) (good : b=true→2≤s.stack.length) :
    (step w b s).1.length=1+(if b then w+1 else 0):=by
  cases b with
  | false=>rfl
  | true=>
    obtain ⟨n,ss⟩:=s
    have hs : 2≤ss.length:=good rfl
    cases ss with
    | nil=>simp at hs
    | cons l more=>
      cases more with
      | nil=>simp at hs
      | cons r more=>simp [step,bridge,stages_size];omega

theorem size_to (w : ℕ) (xs : List Bool) (s : State) (good : legal xs s) :
    (scan w xs s).1.length=xs.length+xs.count true*(w+1):=by
  induction xs generalizing s with
  | nil=>simp [scan]
  | cons b bs ih=>
    simp only [scan,List.length_append,chunk_size w b s good.1,next_step,ih _ good.2,List.length_cons]
    cases b <;> simp [Nat.succ_mul] <;> omega

def startAt (w t k : ℕ):=t+(t-k)*(w+1)

theorem start_of (w : ℕ) (xs : List Bool) (i : ℕ) (hi : i≤xs.length) (good : legal xs ⟨0,[]⟩) :
    (scan w (xs.take i) ⟨0,[]⟩).1.length=startAt w i (history (source xs) i).next:=by
  rw [size_to _ _ _ (good_prefix xs _ good i),at_prefix _ _ hi,next_count,Nat.zero_add]
  have total:=count_bools (xs.take i)
  have len : (xs.take i).length=i:=by simp [hi]
  rw [len] at total ⊢
  have eq : i-(xs.take i).count false=(xs.take i).count true:=by omega
  rw [startAt,eq]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.start_of
