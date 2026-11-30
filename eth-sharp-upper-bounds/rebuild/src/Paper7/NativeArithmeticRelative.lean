import Paper7.NativeArithmeticFile
import Paper7.NativeBooleanValidity

/-! Executable normalization of the original reverse-reference format.
The current predecessor count is public. All original values are kept;
only their register numbering is reversed. -/
namespace Paper7.NativeArithmeticFile
open FinitePrecision

def fromRelative (w base : ℕ) : NativeBoolean.Op→Instruction w
  | .constant b=>⟨0,0,0,NativeBoolean.bit b⟩
  | .add x y=>⟨1,base-1-x,base-1-y,0⟩
  | .sub x y=>⟨2,base-1-x,base-1-y,0⟩
  | .mul x y=>⟨3,base-1-x,base-1-y,0⟩

def absolute (w : ℕ) : ℕ→List NativeBoolean.Op→List (Instruction w)
  | _,[]=>[]
  | base,p::ps=>fromRelative w base p::absolute w (base+1) ps

theorem absolute_length (w base : ℕ) (ps : List NativeBoolean.Op) : (absolute w base ps).length=ps.length := by
  induction ps generalizing base with
  | nil=>rfl
  | cons p ps ih=>simp only [absolute,List.length_cons,ih]

theorem from_earlier (w base : ℕ) (p : NativeBoolean.Op) (positive : 0<base) :
    (fromRelative w base p).first<base ∧ (fromRelative w base p).second<base := by
  cases p <;> dsimp [fromRelative] <;> omega

theorem absolute_valid (w base : ℕ) (ps : List NativeBoolean.Op) (positive : 0<base) :
    Valid base (absolute w base ps) := by
  induction ps generalizing base with
  | nil=>trivial
  | cons p ps ih=>
    obtain ⟨a,b⟩:=from_earlier w base p positive
    exact ⟨a,b,ih (base+1) (by omega)⟩

def Reversed (base : ℕ) (a r : ℕ→Word w) := ∀i,i<base → a (base-1-i)=r i

theorem from_value (w base : ℕ) (p : NativeBoolean.Op) (a r : ℕ→Word w)
    (within : p.Within base) (rel : Reversed base a r) :
    (fromRelative w base p).value a=p.value r := by
  cases p with
  | constant b=>rfl
  | add i j=>exact congrArg₂ (·+·) (rel i within.1) (rel j within.2)
  | sub i j=>exact congrArg₂ (·-·) (rel i within.1) (rel j within.2)
  | mul i j=>exact congrArg₂ (·*·) (rel i within.1) (rel j within.2)

theorem reversed_step (w base : ℕ) (p : NativeBoolean.Op) (a r : ℕ→Word w)
    (within : p.Within base) (rel : Reversed base a r) :
    Reversed (base+1) (Function.update a base ((fromRelative w base p).value a)) (NativeBoolean.step r p) := by
  intro i hi
  cases i with
  | zero=>
    change Function.update a base ((fromRelative w base p).value a) (base+1-1-0)=p.value r
    rw [show base+1-1-0=base by omega,Function.update_self]
    exact from_value w base p a r within rel
  | succ i=>
    have inside : i<base:=by omega
    have index : base+1-1-(i+1)=base-1-i:=by omega
    rw [index,Function.update_of_ne (by omega)]
    exact rel i inside

theorem absolute_reversed (w base : ℕ) (ps : List NativeBoolean.Op) (a r : ℕ→Word w)
    (valid : NativeBoolean.Valid base ps) (rel : Reversed base a r) :
    Reversed (base+ps.length) (run base (absolute w base ps) a) (NativeBoolean.run ps r) := by
  induction ps generalizing base a r with
  | nil=>simpa only [List.length_nil,Nat.add_zero,absolute,run,NativeBoolean.run,List.foldl_nil] using rel
  | cons p ps ih=>
    have head:=valid ⟨0,by simp⟩
    change p.Within (base+0) at head
    rw [Nat.add_zero] at head
    have tail : NativeBoolean.Valid (base+1) ps:=by
      intro i
      have h:=valid ⟨i.val+1,by simp only [List.length_cons];omega⟩
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i.val] using h
    have result:=ih (base+1) (Function.update a base ((fromRelative w base p).value a)) (NativeBoolean.step r p)
      tail (reversed_step w base p a r head rel)
    simpa only [List.length_cons,absolute,run,NativeBoolean.run,List.foldl_cons,Nat.add_assoc,Nat.add_comm 1 ps.length] using result

theorem absolute_output (w base : ℕ) (ps : List NativeBoolean.Op) (r : ℕ→Word w)
    (positive : 0<base) (valid : NativeBoolean.Valid base ps) :
    run base (absolute w base ps) (fun j=>r (base-1-j)) (base+ps.length-1)=NativeBoolean.run ps r 0 := by
  have initial : Reversed base (fun j=>r (base-1-j)) r:=by
    intro i hi
    change r (base-1-(base-1-i))=r i
    congr 1
    omega
  have h:=absolute_reversed w base ps _ r valid initial 0 (by omega)
  simpa only [Nat.sub_zero] using h

#print axioms absolute_output
end Paper7.NativeArithmeticFile
