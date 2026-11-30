import Paper7.NativeArithmeticThresholdUniform

/-! A single actual polynomial clock works for every witness. Padding
a halted physical run adds no accepting witnesses or extra choices. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeArithmeticFile.Threshold
open NativeBinary NativeBoolean.Evaluation WordSimulation.MultiTape Interpreter Flat FinitePrecision

def accept (w n : ℕ) (ps : List (Instruction w)) (t : ℕ) (x : Fin n→Bool) (y : Fin w→Bool) : Bool:=
  let R:=WordSimulation.MultiTape.run verifier.machine
    (verifier.boot (dimensions w n ps.length) (memory (BooleanInput.data w (n+w) ps (inputs x y)))) t
  R.tape ((RecordSource.Physical.Producer.rear (3+verifier.recordPrinter.scratch)).slot 3)
    (workspace w (n+w) ps.length) 0

theorem clocked :
    ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ), n+w≤N → ps.length≤N →
      Valid (base (n+w)) ps → ∀(x : Fin n→Bool) (y : Fin w→Bool),
      accept w n ps (C*(N+1)^e) x y=decide (FiniteThreshold.number y<(value w n ps x y).val) := by
  obtain ⟨C,e,physical⟩:=uniform
  refine ⟨C,e,?_⟩
  intro w n ps N hn hg valid x y
  obtain ⟨t,ht,answer,halt⟩:=physical w n ps N hn hg x y valid
  unfold accept
  rw [←Nat.add_sub_of_le ht,Sequential.run_add,Sequential.halted_run _ _ halt]
  exact answer

#print axioms clocked
end Paper7.NativeArithmeticFile.Threshold
