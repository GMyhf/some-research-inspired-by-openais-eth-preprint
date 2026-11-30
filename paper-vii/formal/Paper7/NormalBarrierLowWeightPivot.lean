import Paper7.NormalBarrierLowWeightStates
namespace Paper7.NormalBarrier.LowWeight
def bit (xs:List Bool) (i:ℕ):Bool:=xs[i]?.getD false
def movable (d:ℕ) (xs:List Bool) (i:ℕ):Prop:=i<xs.length ∧ bit xs i=false ∧ (xs.take i).count true<d
def hasMove (d:ℕ) (xs:List Bool):Prop:=∃i,movable d xs i
def later (d:ℕ) (xs:List Bool) (i:ℕ):Prop:=∃j,i<j ∧ movable d xs j

theorem bit_cons_zero (b:Bool) (bs:List Bool):bit (b::bs) 0=b:=rfl
theorem bit_cons_succ (b:Bool) (bs:List Bool) (i:ℕ):bit (b::bs) (i+1)=bit bs i:=rfl
theorem bit_clear (n i:ℕ):bit (List.replicate n false) i=false:=by
  by_cases h:i<n
  · simp [bit,List.getElem?_eq_getElem (by simpa using h:i<(List.replicate n false).length)]
  · simp [bit,List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt h): (List.replicate n false).length ≤ i)]
theorem movable_zero (b:Bool) (bs:List Bool) (d:ℕ):movable d (b::bs) 0 ↔ b=false ∧ 0<d:=by simp [movable,bit_cons_zero]
theorem movable_succ (b:Bool) (bs:List Bool) (d i:ℕ):
    movable d (b::bs) (i+1) ↔ movable (d-b.toNat) bs i:=by
  cases b <;>simp [movable,bit_cons_succ];omega
theorem no_capacity (xs:List Bool) (i:ℕ):¬movable 0 xs i:=by simp [movable]
theorem none_move (xs:List Bool):¬hasMove 0 xs:=by simp [hasMove,no_capacity]
theorem none_later (xs:List Bool) (i:ℕ):¬later 0 xs i:=by simp [later,no_capacity]
theorem later_zero (b:Bool) (bs:List Bool) (d:ℕ):later d (b::bs) 0 ↔ hasMove (d-b.toNat) bs:=by
  constructor
  · rintro ⟨j,h,a⟩;cases j with|zero=>omega|succ j=>exact ⟨j,(movable_succ ..).mp a⟩
  · rintro ⟨j,a⟩;exact ⟨j+1,by omega,(movable_succ ..).mpr a⟩
theorem later_succ (b:Bool) (bs:List Bool) (d i:ℕ):later d (b::bs) (i+1) ↔ later (d-b.toNat) bs i:=by
  constructor
  · rintro ⟨j,h,a⟩;cases j with|zero=>omega|succ j=>exact ⟨j,by omega,(movable_succ ..).mp a⟩
  · rintro ⟨j,h,a⟩;exact ⟨j+1,by omega,(movable_succ ..).mpr a⟩
theorem split_moves (b:Bool) (bs:List Bool) (d:ℕ):hasMove d (b::bs) ↔ (b=false∧0<d) ∨ hasMove (d-b.toNat) bs:=by
  constructor
  · rintro ⟨i,a⟩;cases i with|zero=>exact Or.inl ((movable_zero ..).mp a)|succ i=>exact Or.inr ⟨i,(movable_succ ..).mp a⟩
  · rintro (a|⟨i,a⟩);exact ⟨0,(movable_zero ..).mpr a⟩;exact ⟨i+1,(movable_succ ..).mpr a⟩

theorem any_move (xs:List Bool) (d:ℕ):(successor d xs).isSome=true ↔ hasMove d xs:=by
  induction xs generalizing d with
  | nil=>cases d <;>simp [successor,hasMove,movable]
  | cons b bs ih=>cases d with
    | zero=>simp [none_move,successor]
    | succ d=>cases b <;>simp [successor,split_moves,ih]

def target (d:ℕ) (xs:List Bool):List Bool:=(successor d xs).getD (List.replicate xs.length false)
noncomputable def outputBit (d:ℕ) (xs:List Bool) (i:ℕ):Bool:=by
  classical exact decide (movable d xs i ∧ ¬later d xs i) || (bit xs i && decide (later d xs i))

theorem digit (xs:List Bool) (d i:ℕ):bit (target d xs) i=outputBit d xs i:=by
  classical
  induction xs generalizing d i with
  | nil=>cases d <;>simp [target,successor,bit,outputBit,movable,later]
  | cons b bs ih=>
    cases d with
    | zero=>simp [target,successor,bit_clear,outputBit,no_capacity,none_later]
    | succ d=>
      cases b with
      | false=>
        cases nxt:successor (d+1) bs with
        | none=>
          have no:¬hasMove (d+1) bs:=fun h=>by simpa only [nxt,Option.isSome_none,Bool.false_eq_true] using (any_move bs (d+1)).mpr h
          have noLater (j:ℕ):¬later (d+1) bs j:=fun ⟨k,_,q⟩=>no ⟨k,q⟩
          have noSlot (j:ℕ):¬movable (d+1) bs j:=fun a=>no ⟨j,a⟩
          cases i <;>simp [target,successor,nxt,outputBit,movable_zero,movable_succ,later_zero,later_succ,no,noLater,noSlot,bit_cons_zero,bit_cons_succ,bit_clear]
        | some r=>
          have yes:hasMove (d+1) bs:=(any_move bs _).mp (by simp [nxt])
          cases i with
          | zero=>simp [target,successor,nxt,outputBit,movable_zero,later_zero,bit_cons_zero,yes]
          | succ i=>simpa [target,successor,nxt,outputBit,movable_succ,later_succ,bit_cons_succ] using ih (d+1) i
      | true=>
        cases nxt:successor d bs with
        | none=>
          have no:¬hasMove d bs:=fun h=>by simpa only [nxt,Option.isSome_none,Bool.false_eq_true] using (any_move bs d).mpr h
          have noLater (j:ℕ):¬later d bs j:=fun ⟨k,_,q⟩=>no ⟨k,q⟩
          have noSlot (j:ℕ):¬movable d bs j:=fun a=>no ⟨j,a⟩
          cases i <;>simp [target,successor,nxt,outputBit,movable_zero,movable_succ,later_zero,later_succ,no,noLater,noSlot,bit_cons_zero,bit_cons_succ,bit_clear]
        | some r=>
          have yes:hasMove d bs:=(any_move bs _).mp (by simp [nxt])
          cases i with
          | zero=>simp [target,successor,nxt,outputBit,movable_zero,later_zero,bit_cons_zero,yes]
          | succ i=>simpa [target,successor,nxt,outputBit,movable_succ,later_succ,bit_cons_succ] using ih d i

end Paper7.NormalBarrier.LowWeight
#print axioms Paper7.NormalBarrier.LowWeight.any_move
#print axioms Paper7.NormalBarrier.LowWeight.digit

