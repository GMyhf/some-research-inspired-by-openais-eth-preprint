import Paper7.NativeArithmeticAppend
import Paper7.NativeBooleanInputBank
import Paper7.SharedCircuit

/-! Explicit two-record compilation of every node in the original shared
arithmetic program. Constants carry their full words; fan-out remains
an address, and every original register has a retained target address. -/
namespace Paper7.NativeArithmeticFile.Shared
open FinitePrecision SharedCircuit

def bank (n : ℕ):=18*(n+1)
def address (n g : ℕ) (i : Fin g):=bank n+2*(g-1-i.val)+1

theorem bank_positive (n : ℕ) : 0<bank n:=by dsimp [bank];omega
theorem input_inside (n : ℕ) (i : Fin n) : 18*(i.val+1)<bank n:=by dsimp [bank];omega
theorem address_inside (n g : ℕ) (i : Fin g) : address n g i<bank n+2*g:=by
  dsimp [address]
  have h:=i.isLt
  omega

def one (w : ℕ) : Instruction w:=⟨0,0,0,1⟩

def gate (w n g : ℕ) : ArithGate (Fin n) (Word w) g→Instruction w
  | .input i=>⟨1,18*(i.val+1),0,0⟩
  | .constant c=>⟨0,0,0,c⟩
  | .add i j=>⟨1,address n g i,address n g j,0⟩
  | .sub i j=>⟨2,address n g i,address n g j,0⟩
  | .mul i j=>⟨3,address n g i,address n g j,0⟩
  | .oneMinus i=>⟨2,bank n+2*g,address n g i,0⟩

def compile (w n : ℕ) : {g : ℕ}→Program (ArithGate (Fin n) (Word w)) g→List (Instruction w)
  | _,.empty=>[]
  | g+1,.push p a=>compile w n p++[one w,gate w n g a]

theorem compile_length (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) :
    (compile w n p).length=2*g:=by
  induction p with
  | empty=>rfl
  | push p a ih=>simp only [compile,List.length_append,List.length_cons,List.length_nil,ih];omega

theorem gate_inside (w n g : ℕ) (a : ArithGate (Fin n) (Word w) g) :
    (gate w n g a).first<bank n+2*g+1 ∧ (gate w n g a).second<bank n+2*g+1 := by
  have positive:=bank_positive n
  cases a with
  | input i=>have h:=input_inside n i;dsimp [gate];omega
  | constant c=>dsimp [gate];omega
  | add i j=>have hi:=address_inside n g i;have hj:=address_inside n g j;exact ⟨by dsimp [gate];omega,by dsimp [gate];omega⟩
  | sub i j=>have hi:=address_inside n g i;have hj:=address_inside n g j;exact ⟨by dsimp [gate];omega,by dsimp [gate];omega⟩
  | mul i j=>have hi:=address_inside n g i;have hj:=address_inside n g j;exact ⟨by dsimp [gate];omega,by dsimp [gate];omega⟩
  | oneMinus i=>have hi:=address_inside n g i;exact ⟨by dsimp [gate];omega,by dsimp [gate];omega⟩

theorem compile_valid (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) :
    Valid (bank n) (compile w n p):=by
  induction p with
  | empty=>trivial
  | @push g p a ih=>
    rw [compile,valid_append,compile_length]
    have positive:=bank_positive n
    exact ⟨ih,by dsimp [Valid,one];exact ⟨by omega,by omega,(gate_inside w n g a).1,(gate_inside w n g a).2,trivial⟩⟩

#print axioms compile_valid
end Paper7.NativeArithmeticFile.Shared
