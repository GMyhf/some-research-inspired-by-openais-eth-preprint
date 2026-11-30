import Paper7.SharedCircuit

namespace Paper7.SharedCircuit

def ArithGate.renameInputs (f : I→J) {g : ℕ} : ArithGate I R g→ArithGate J R g
  | .input i=>.input (f i)
  | .constant c=>.constant c
  | .add i j=>.add i j
  | .sub i j=>.sub i j
  | .mul i j=>.mul i j
  | .oneMinus i=>.oneMinus i

def Program.renameInputs (f : I→J) : {g : ℕ}→Program (ArithGate I R) g→Program (ArithGate J R) g
  | _,.empty=>.empty
  | _,.push p a=>.push (p.renameInputs f) (a.renameInputs f)

theorem renamed_values [Ring R] (f : I→J) {g : ℕ} (p : Program (ArithGate I R) g)
    (x : J→R) (i : Fin g) : (p.renameInputs f).values x i=p.values (x ∘ f) i:=by
  induction p with
  | empty=>exact i.elim0
  | push p a ih=>
    refine Fin.cases ?_ (fun j=>ih j) i
    cases a with
    | input j=>rfl
    | constant c=>rfl
    | add j k=>exact congrArg₂ (·+·) (ih j) (ih k)
    | sub j k=>exact congrArg₂ (·-·) (ih j) (ih k)
    | mul j k=>exact congrArg₂ (·*·) (ih j) (ih k)
    | oneMinus j=>exact congrArg (1-·) (ih j)

#print axioms renamed_values
end Paper7.SharedCircuit
