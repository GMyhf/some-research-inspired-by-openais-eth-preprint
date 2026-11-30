import Paper7.DNNFOriginalPublicNodeOrigins

/-! The scalar recurrence for the ordinal stack is exact at every
prefix. Level zero is the next unused leaf ordinal. Subsequent levels
are the top-to-bottom stack, with one bit per candidate ordinal. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins

def advance (s : State) (join : Bool) : State:=
  if join then ⟨s.next,s.stack.tail⟩ else ⟨s.next+1,s.next::s.stack⟩

theorem next_step (w : ℕ) (b : Bool) (s : State) : (step w b s).2=advance s b:=by
  obtain ⟨n,xs⟩:=s
  cases b with
  | false=>rfl
  | true=>cases xs with | nil=>rfl | cons a xs=>cases xs <;> rfl

theorem last_state (w : ℕ) (xs : List Bool) (s : State): (scan w xs s).2=xs.foldl advance s:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>simp only [scan,List.foldl_cons,ih,next_step]

def source (xs : List Bool) (i : ℕ):=xs[i]?.getD false
def history (f : ℕ→Bool) : ℕ→State
  | 0=>⟨0,[]⟩
  | t+1=>advance (history f t) (f t)

theorem at_prefix (xs : List Bool) (t : ℕ) (ht : t≤xs.length) :
    history (source xs) t=(xs.take t).foldl advance ⟨0,[]⟩:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have h : t<xs.length:=ht
    rw [history,ih h.le,List.take_succ_eq_append_getElem h,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp [source,h]

theorem scanned_at (w : ℕ) (xs : List Bool) (t : ℕ) (ht : t≤xs.length) :
    history (source xs) t=(scan w (xs.take t) ⟨0,[]⟩).2:=by
  rw [last_state,at_prefix _ _ ht]

theorem height_le (f : ℕ→Bool) (t : ℕ) : (history f t).stack.length≤t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    simp only [history,advance]
    split
    · change (history f t).stack.tail.length≤t+1
      simp only [List.length_tail];omega
    · change (history f t).stack.length+1≤t+1
      omega

def lane (s : State) : ℕ→ℕ→Bool
  | 0,j=>decide (s.next=j)
  | h+1,j=>decide (s.stack[h]?=some j)

theorem initial_lane (h j : ℕ) :
    lane ⟨0,[]⟩ h j=if h=0 then decide (0=j) else false:=by
  cases h <;> simp [lane]

theorem lane_after (s : State) (b : Bool) (h j : ℕ) :
    lane (advance s b) h j=
      if b then (if h=0 then lane s 0 j else lane s (h+1) j)
      else if h=0 then (if j=0 then false else lane s 0 (j-1)) else lane s (h-1) j:=by
  cases b with
  | true=>
    cases h with
    | zero=>rfl
    | succ h=>simp [advance,lane,List.getElem?_tail]
  | false=>
    cases h with
    | zero=>cases j <;> simp [advance,lane]
    | succ h=>cases h <;> simp [lane,advance]

theorem beyond (f : ℕ→Bool) (t h j : ℕ) (outside : t≤h) : lane (history f t) (h+1) j=false:=by
  simp [lane,List.getElem?_eq_none ((height_le f t).trans outside)]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.scanned_at
