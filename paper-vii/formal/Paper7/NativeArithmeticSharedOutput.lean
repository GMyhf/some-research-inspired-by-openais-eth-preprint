import Paper7.NativeArithmeticSharedValues

/-! Any retained shared output is exported as the last actual record.
The extra copy is an ordinary addition to the retained zero anchor. -/
namespace Paper7.NativeArithmeticFile.Shared
open FinitePrecision SharedCircuit

def outputFile (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) : List (Instruction w):=
  compile w n p++[⟨1,address n g o,0,0⟩]

theorem output_length (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) :
    (outputFile w n p o).length=2*g+1:=by simp only [outputFile,List.length_append,compile_length,List.length_cons,List.length_nil]

theorem output_valid (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g) :
    Valid (bank n) (outputFile w n p o):=by
  rw [outputFile,valid_append,compile_length]
  refine ⟨compile_valid w n p,?_⟩
  exact ⟨address_inside n g o,by change 0<bank n+2*g;have h:=bank_positive n;omega,trivial⟩

theorem output_value (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g) (o : Fin g)
    (x : Fin n→Bool) :
    run (bank n) (outputFile w n p o) (NativeBoolean.bankWord n x)
      (bank n+(outputFile w n p o).length-1)=p.values (NativeBoolean.bit ∘ x) o := by
  rw [output_length,outputFile,run_append,compile_length]
  have idx : bank n+(2*g+1)-1=bank n+2*g:=by omega
  rw [idx,run,run,Function.update_self]
  change run (bank n) (compile w n p) (NativeBoolean.bankWord n x) (address n g o)+
    run (bank n) (compile w n p) (NativeBoolean.bankWord n x) 0=_
  rw [compile_values,run_old _ _ _ 0 (bank_positive n),NativeBoolean.bank_zero n x 0 (by omega),add_zero]

#print axioms output_value
end Paper7.NativeArithmeticFile.Shared
