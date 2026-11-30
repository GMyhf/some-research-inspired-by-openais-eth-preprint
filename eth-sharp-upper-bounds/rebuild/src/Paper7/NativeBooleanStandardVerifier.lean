import Paper7.NativeBooleanStandardPair
import Paper7.NativeBooleanRawClock

/-! One genuine fixed standard two-track verifier for all valid
original width-one arithmetic files, with a polynomial bound on every input. -/
namespace Paper7.NativeBoolean.StandardCount
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
open ReductionLanguages CircuitLanguages.Preparation NativeArithmeticFile
open BinaryCode BinaryQuery Evaluation

theorem verifier : ∃V : Verifier,∀n ops,Valid (base n) ops→∀y : Fin (7*(oneBit n ops).write.length+1)→Bool,
    Accepts V.decider (pair (query (oneBit n ops)) y) ↔
      tailZero n y ∧ valueOne n ops (restricted (witness_fits (oneBit n ops)) y)=1:=by
  obtain ⟨C,e,time⟩:=clocked
  obtain ⟨V,checked⟩:=FamilyDecision.verifier (family exporter C e)
  refine ⟨V,?_⟩
  intro n ops legal y
  rw [checked,paired]
  have output (zeros : tailZero n y) : observed exporter C e (21*(oneBit n ops).write.length+2) (oneBit n ops) y=
      decide (valueOne n ops (restricted (witness_fits (oneBit n ops)) y)=1):=by
    rw [original_run exporter C e _ _ y zeros]
    exact time n ops legal _ _ (by omega)
  constructor
  · rintro ⟨zeros,bit_⟩
    rw [output zeros,decide_eq_true_eq] at bit_
    exact ⟨zeros,bit_⟩
  · rintro ⟨zeros,bit_⟩
    exact ⟨zeros,by rw [output zeros,decide_eq_true_eq];exact bit_⟩

#print axioms verifier
end Paper7.NativeBoolean.StandardCount
