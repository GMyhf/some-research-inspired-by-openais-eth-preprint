import Paper7.NativeFamilyTableauDescription
import Paper7.NativeArithmeticQueryTerms
import Paper7.NativeBooleanFileBits

/-! The printed one-bit query literally reproduces the full fixed-clock
weight verifier. Public file bits are retained as the actual supplied
prefix; the only varying suffix consists of the original choices. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBinary

def description (C e w n g N : ℕ):=
  FamilyTableau.description verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm (values w n g N)

theorem data_length (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (x : Fin (n+w)→Bool) :
    (BooleanInput.data w (n+w) ps x).length=inputTerm.eval (values w n ps.length N) := by
  rw [input_term]
  simp only [BooleanInput.data,List.length_append,List.length_ofFn,file_length]
  rfl

def bits (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (x : Fin n→Bool) (y : Fin w→Bool):=
  fileBits (BooleanInput.data w (n+w) ps (inputs x y)) (inputTerm.eval (values w n ps.length N))
    (data_length w n ps N (inputs x y))

theorem bit_file (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (x : Fin n→Bool) (y : Fin w→Bool) :
    List.ofFn (bits w n ps N x y)=BooleanInput.data w (n+w) ps (inputs x y):=file_bits ..

theorem template_bounds (C e w n g N : ℕ) (hn : n+w≤N) (hg : g≤N) :
    (∀j,(parameters j).eval (values w n g N)≤supportTerm.eval (values w n g N)) ∧
    inputTerm.eval (values w n g N)≤supportTerm.eval (values w n g N) ∧
    resultTerm.eval (values w n g N)≤supportTerm.eval (values w n g N)+(clockTerm C e).eval (values w n g N) := by
  have inputBound:=(parameters_bound w n g N hn hg).2.2.2.1
  have resultBound:=(parameters_bound w n g N hn hg).2.2.2.2
  have vBound:=values_bound w n g N hn hg
  rw [support_term,input_term,result_term]
  refine ⟨?_,by nlinarith only [inputBound],by nlinarith only [resultBound]⟩
  intro j
  have h:=vBound (Fin.castAdd 1 j)
  change values w n g N (Fin.castAdd 1 j)≤64*(N+1)^2
  nlinarith only [h]

theorem original {R : Type} [Ring R] (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ)
    (hn : n+w≤N) (hg : ps.length≤N) (x : Fin n→Bool) (y : Fin w→Bool) :
    NativeBoolean.run (description C e w n ps.length N).body
      (NativeBoolean.initial (R:=R) (NativeBoolean.inputPorts (description C e w n ps.length N).inputs) (bits w n ps N x y)) 0=
      NativeBoolean.bit (accept w n ps (C*(N+1)^e) x y) := by
  obtain ⟨bounds,fit,range⟩:=template_bounds C e w n ps.length N hn hg
  have h:=FamilyTableau.description_value (R:=R) verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm
    (values w n ps.length N) bounds fit range (bits w n ps N x y)
  rw [bit_file,parameters_value,clock_term,result_term] at h
  exact h

#print axioms original
end Paper7.NativeArithmeticFile.Threshold.Query
