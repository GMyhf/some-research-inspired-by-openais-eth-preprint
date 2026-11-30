import Paper7.NativeBooleanPrefix
import Paper7.NativeBooleanInputBank

/-! An explicit native prelude installs public literals and original
private inputs in a new retained register bank. Copies address the
same untouched original input slots throughout the prelude. -/
namespace Paper7.NativeBoolean.Specialize

abbrev Literal (n : ℕ):=Bool⊕Fin n
def literalValue {R : Type} [Ring R] (x : Fin n→Bool) : Literal n→R
  | .inl b=>bit b
  | .inr i=>bit (x i)

def emit (n before : ℕ) : Literal n→Op
  | .inl b=>.constant b
  | .inr i=>.add (before+18*(n-1-i.val)) (before+18*n)

def code (n : ℕ) : ℕ→List (Literal n)→List Op
  | _,[]=>[]
  | before,a::as=>emit n before a::code n (before+1) as

theorem code_length (n before : ℕ) (as : List (Literal n)) : (code n before as).length=as.length:=by
  induction as generalizing before with
  | nil=>rfl
  | cons a as ih=>simp only [code,List.length_cons,ih]

theorem initial_literal {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) (i : Fin n) :
    initial (R:=R) (inputPorts n) x (18*(n-1-i.val))=bit (x i) := by
  have h:=bank_reverse (R:=R) n x (18*(i.val+1)+17) (by have h:=i.isLt;omega)
  have idx : 18*(n+1)-1-(18*(i.val+1)+17)=18*(n-1-i.val):=by have h:=i.isLt;omega
  rw [idx,bank_literal n x i 17 (by omega)] at h
  exact h

theorem initial_zero {R : Type} [Ring R] (n : ℕ) (x : Fin n→Bool) :
    initial (R:=R) (inputPorts n) x (18*n)=0 := by
  have h:=bank_reverse (R:=R) n x 17 (by omega)
  rw [show 18*(n+1)-1-17=18*n from by omega,bank_zero n x 17 (by omega)] at h
  exact h

theorem emit_value {R : Type} [Ring R] (n before : ℕ) (a : Literal n) (x : Fin n→Bool) (s : ℕ→R)
    (old : ∀j,s (before+j)=initial (inputPorts n) x j) : (emit n before a).value s=literalValue x a := by
  cases a with
  | inl b=>rfl
  | inr i=>change s (before+18*(n-1-i.val))+s (before+18*n)=bit (x i);rw [old,old,initial_literal,initial_zero,add_zero]

theorem emit_inside (n before : ℕ) (a : Literal n) : (emit n before a).Within (18*(n+1)+before):=by
  cases a with
  | inl b=>trivial
  | inr i=>dsimp [emit,Op.Within];have h:=i.isLt;omega

theorem code_valid (n before : ℕ) (as : List (Literal n)) : Valid (18*(n+1)+before) (code n before as):=by
  induction as generalizing before with
  | nil=>intro i;exact i.elim0
  | cons a as ih=>
    rw [code,valid_cons]
    exact ⟨emit_inside n before a,by simpa only [Nat.add_assoc] using ih (before+1)⟩

theorem code_value {R : Type} [Ring R] (n before : ℕ) (as : List (Literal n)) (x : Fin n→Bool) (s : ℕ→R)
    (old : ∀j,s (before+j)=initial (inputPorts n) x j) (i : Fin as.length) :
    run (code n before as) s (as.length-1-i.val)=literalValue x (as.get i) := by
  induction as generalizing before s with
  | nil=>exact i.elim0
  | cons a as ih=>
    let t:=step s (emit n before a)
    have tail (j : ℕ) : t (before+1+j)=initial (inputPorts n) x j:=by
      rw [show before+1+j=(before+j)+1 from by omega]
      exact old j
    refine Fin.cases ?_ (fun j=>?_) i
    · change run (code n (before+1) as) t ((a::as).length-1-0)=literalValue x a
      have h:=old_value (code n (before+1) as) t 0
      simp only [code_length,Nat.add_zero] at h
      have at_ : (a::as).length-1-0=as.length:=by simp
      rw [at_,h]
      exact emit_value n before a x s old
    · change run (code n (before+1) as) t ((as.length+1)-1-(j.val+1))=literalValue x (as.get j)
      rw [show as.length+1-1-(j.val+1)=as.length-1-j.val from by omega]
      exact ih (before+1) t tail j

#print axioms code_value
end Paper7.NativeBoolean.Specialize
