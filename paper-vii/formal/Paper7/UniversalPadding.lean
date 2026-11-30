import Paper7.UniversalOutput

namespace Paper7.UniversalPadding

open SharedCircuit

variable {I J : Type}

def gateMap (f : I → J) {n : ℕ} : BoolGate I n → BoolGate J n
  | .input i => .input (f i)
  | .constant b => .constant b
  | .nand i j => .nand i j

def inputMap (f : I → J) : {n : ℕ} → Program (BoolGate I) n → Program (BoolGate J) n
  | _, .empty => .empty
  | _, .push p g => .push (inputMap f p) (gateMap f g)

theorem inputMap_value (f : I → J) {n : ℕ} (p : Program (BoolGate I) n) (x : J → Bool) :
    (inputMap f p).run (BoolGate.interpret x)=p.run (BoolGate.interpret (x ∘ f)) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    simp only [inputMap,Program.run,ih]
    cases g <;> rfl

def pad {n : ℕ} (p : Program (BoolGate I) n) : (k : ℕ) → Program (BoolGate I) (n+k)
  | 0 => p
  | k+1 => .push (pad p k) (.constant false)

def shifted {n : ℕ} (o : Fin n) : (k : ℕ) → Fin (n+k)
  | 0 => o
  | k+1 => (shifted o k).succ

theorem pad_value {n : ℕ} (p : Program (BoolGate I) n) (o : Fin n) (k : ℕ) (x : I → Bool) :
    (pad p k).run (BoolGate.interpret x) (shifted o k)=p.run (BoolGate.interpret x) o := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

def padded {m n : ℕ} (p : Program (BoolGate (Fin m)) n) :
    Program (BoolGate (Fin (n+m+1))) (n+m+1) :=
  pad (inputMap (fun i => (⟨i.val,by omega⟩ : Fin (n+m+1))) p) (m+1)

def paddedOutput {m n : ℕ} (o : Fin n) : Fin (n+m+1) := shifted o (m+1)

def data {m n : ℕ} (x : Fin m → Bool) : Fin (n+m+1) → Bool :=
  fun i => if h : i.val<m then x ⟨i.val,h⟩ else false

theorem padded_value {m n : ℕ} (p : Program (BoolGate (Fin m)) n) (o : Fin n) (x : Fin m → Bool) :
    (padded p).run (BoolGate.interpret (data (n:=n) x)) (paddedOutput (m:=m) o)=
      p.run (BoolGate.interpret x) o := by
  rw [padded,paddedOutput,pad_value,inputMap_value]
  have he : data (n:=n) x ∘ (fun i : Fin m => (⟨i.val,by omega⟩ : Fin (n+m+1)))=x := by
    funext i
    simp [data,i.isLt]
  rw [he]

theorem universal {m n : ℕ} (p : Program (BoolGate (Fin m)) n) (o : Fin n) (x : Fin m → Bool) :
    (UniversalOutput.verifier (n+m+1)).eval
      (UniversalSemantics.assignment (UniversalOutput.description (padded p) (paddedOutput (m:=m) o))
        (data (n:=n) x))=p.run (BoolGate.interpret x) o := by
  rw [UniversalOutput.correct,padded_value]

#print axioms inputMap_value
#print axioms pad_value
#print axioms universal

end Paper7.UniversalPadding
