import Paper7.NativeBooleanValidity

/-! A legal relative-reference program depends only on its declared
initial prefix. Additional older retained registers do not alter it. -/
namespace Paper7.NativeBoolean

def Prefix {R : Type} (bound : ℕ) (s t : ℕ→R):=∀i,i<bound → s i=t i

theorem within_mono (op : Op) (a b : ℕ) (le : a≤b) (valid : op.Within a) : op.Within b:=by
  cases op <;> dsimp [Op.Within] at * <;> omega

theorem valid_mono (ops : List Op) (a b : ℕ) (le : a≤b) (valid : Valid a ops) : Valid b ops:=by
  intro i
  exact within_mono _ _ _ (Nat.add_le_add_right le i.val) (valid i)

theorem valid_cons (base : ℕ) (op : Op) (ops : List Op) :
    Valid base (op::ops) ↔ op.Within base ∧ Valid (base+1) ops:=by
  constructor
  · intro h
    refine ⟨by simpa only [List.get_eq_getElem,List.getElem_cons_zero,Nat.add_zero] using h ⟨0,by simp⟩,?_⟩
    intro i
    have h':=h ⟨i.val+1,by simp only [List.length_cons];omega⟩
    simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i.val] using h'
  · rintro ⟨head,tail⟩ i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [List.get_eq_getElem,List.getElem_cons_zero,Nat.add_zero] using head
    · simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j.val] using tail j

theorem op_prefix {R : Type} [Ring R] (base : ℕ) (op : Op) (s t : ℕ→R)
    (valid : op.Within base) (same : Prefix base s t) : op.value s=op.value t:=by
  cases op with
  | constant b=>rfl
  | add i j=>exact congrArg₂ (·+·) (same i valid.1) (same j valid.2)
  | sub i j=>exact congrArg₂ (·-·) (same i valid.1) (same j valid.2)
  | mul i j=>exact congrArg₂ (·*·) (same i valid.1) (same j valid.2)

theorem step_prefix {R : Type} [Ring R] (base : ℕ) (op : Op) (s t : ℕ→R)
    (valid : op.Within base) (same : Prefix base s t) : Prefix (base+1) (step s op) (step t op):=by
  intro i hi
  cases i with
  | zero=>exact op_prefix base op s t valid same
  | succ i=>exact same i (by omega)

theorem run_prefix {R : Type} [Ring R] (base : ℕ) (ops : List Op) (s t : ℕ→R)
    (valid : Valid base ops) (same : Prefix base s t) : Prefix (base+ops.length) (run ops s) (run ops t):=by
  induction ops generalizing base s t with
  | nil=>simpa only [List.length_nil,Nat.add_zero] using same
  | cons op ops ih=>
    obtain ⟨head,tail⟩:=(valid_cons base op ops).mp valid
    have h:=ih (base+1) (step s op) (step t op) tail (step_prefix base op s t head same)
    simpa only [run,List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_comm 1 ops.length] using h

#print axioms run_prefix
end Paper7.NativeBoolean
