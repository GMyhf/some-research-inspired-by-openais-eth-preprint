import Paper7.DNNFOriginalPublicStableFilter

/-! The decision to copy a child slot is computed from both physical
banks, including both sets' actual validity flags and every name bit. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream SourceTape SourceTape.BagSource BagScan ClauseScan
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula Origins.Operand

def atSlot (base a u : Term d):=base.plus (Term.bin .stride u a)
def digit (base a u j : Term d):=(atSlot base a u).plus j

theorem slot_value (base a u : Term d) (v : Fin d→ℕ) : (atSlot base a u).eval v=location (base.eval v) (a.eval v) (u.eval v):=rfl
theorem digit_value (base a u j : Term d) (v : Fin d→ℕ) : (digit base a u j).eval v=cell (base.eval v) (a.eval v) (u.eval v) (j.eval v):=rfl

def allowed (X Y a q u : Term d):=
  let loc:=atSlot X a u
  binary (fun active found=>active && !found) (.bit loc) (inBank (inc loc) Y a q)

theorem bank (x : Fin m) (ys : List (Fin m)) (mem : ℤ→Bool) (pos b q : ℕ)
    (size : ys.length≤q) (bits : ∀j : Fin (addressWidth m),mem (pos+j.val:ℕ)=x.val.testBit j.val) (data : BankAt mem b q ys) :
    (List.range q).any (fun s=>observed mem pos (location b (addressWidth m) s) (addressWidth m))=decide (x∈ys):=by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨s,mem_,hit⟩;rw [named_slot mem x ys pos b q s (List.mem_range.mp mem_) bits data] at hit
    exact List.mem_of_getElem? (of_decide_eq_true hit)
  · intro hit;obtain ⟨s,eq_⟩:=List.getElem?_of_mem hit
    have range:s<q:=(List.getElem?_eq_some_iff.mp eq_).1.trans_le size
    exact ⟨s,List.mem_range.mpr range,(named_slot mem x ys pos b q s range bits data).trans (decide_eq_true eq_)⟩

theorem data_before {b w a u j : ℕ} (hu:u<w) (hj:j<a+1) : cell b a u j<location b a w:=by
  have cap:=cell_room b a w u hu;unfold cell;omega

theorem transfer (xs : List (Fin m)) (old mem : ℤ→Bool) (D b w : ℕ) (cap : location b (addressWidth m) w≤D)
    (stable : agree D old mem) (data : BankAt old b w xs): BankAt mem b w xs:=by
  intro u hu j hj
  exact (stable _ ((data_before hu hj).trans_le cap)).symm.trans (data u hu j hj)

theorem allow_result (X Y a q u : Term d) (v : Fin d→ℕ) (mem : ℤ→Bool) (xs ys : List (Fin m)) (w dst : ℕ)
    (width : a.eval v=addressWidth m) (ux : u.eval v<w) (size : ys.length≤q.eval v)
    (oldX : BankAt mem (X.eval v) w xs) (oldY : BankAt mem (Y.eval v) (q.eval v) ys)
    (low : location (X.eval v) (a.eval v) w≤dst) (high : location (Y.eval v) (a.eval v) (q.eval v)≤dst):
    (allowed X Y a q u).Yields v mem dst (keep ys xs[u.eval v]?):=by
  let addr:=atSlot X a u
  let f:=addr.eval v
  have endX:f+1+a.eval v≤dst:=(cell_room (X.eval v) (a.eval v) w (u.eval v) ux).trans low
  have tag:mem (f:ℕ)=(xs[u.eval v]?).isSome:=by
    have hit:=oldX _ ux 0 (by omega)
    simpa only [cell,Nat.add_zero,packed,word,f,addr,slot_value,width] using hit
  have name (j : Fin (addressWidth m)) : mem (f+1+j.val:ℕ)=word xs[u.eval v]? (j.val+1):=by
    have hit:=oldX _ ux (j.val+1) (Nat.succ_lt_succ j.isLt)
    simpa only [f,addr,slot_value,width,cell,packed,Nat.add_assoc,show 1+j.val=j.val+1 by omega] using hit
  have safeMem:(inBank (inc addr) Y a q).safe v dst:=by
    apply bank_safe
    · exact endX
    · intro i hi;exact (cell_room _ _ _ _ hi).trans high
  have safeTag:(Formula.bit addr).safe v dst:=show f<dst by omega
  refine ⟨⟨safeTag,safeMem⟩,?_⟩
  change (binary _ (.bit addr) (inBank (inc addr) Y a q)).value v mem=_
  rw [binary_value]
  change (mem (f:ℕ) && !((inBank (inc addr) Y a q).value v mem))=_
  rw [tag]
  cases opt:xs[u.eval v]? with
  | none=>rfl
  | some x=>
    have key (j : Fin (addressWidth m)):mem (f+1+j.val:ℕ)=x.val.testBit j.val:=by rw [name,opt];rfl
    have lookup:=bank x ys mem (f+1) (Y.eval v) (q.eval v) size key oldY
    rw [bank_observed]
    change (true && !(List.range (q.eval v)).any (fun s=>observed mem (f+1) (location (Y.eval v) (a.eval v) s) (a.eval v)))=_
    rw [width,lookup];simp [keep]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.allow_result
