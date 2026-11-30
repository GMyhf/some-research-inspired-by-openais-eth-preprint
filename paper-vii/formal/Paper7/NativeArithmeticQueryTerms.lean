import Paper7.NativeArithmeticThresholdSize
import Paper7.NativeArithmeticThresholdClock
import Paper7.WordMultiTapeUniformTableau

namespace Paper7.NativeArithmeticFile.Threshold.Query
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open WordSimulation.MultiTape.UniformTableau

def values (w n g N : ℕ) : Fin 4→ℕ:=![n+w,w,g,N]
def parameters : Fin 3→Term 4:=fun i=>.var (Fin.castAdd 1 i)
def countTerm : Term 4:=((Term.constant 18).times ((Term.var 0).plus (.constant 1))).plus (.var 2)
def inputTerm : Term 4:=((Term.var 2).times (spanTerm (.var 1) countTerm)).plus (.var 0)
def supportTerm : Term 4:=(Term.constant 64).times (Fixed.power ((Term.var 3).plus (.constant 1)) 2)
def clockTerm (C e : ℕ) : Term 4:=(Term.constant C).times (Fixed.power ((Term.var 3).plus (.constant 1)) e)
def resultTerm : Term 4:=inputTerm.plus (countTerm.times (.var 1))

theorem parameters_value (w n g N : ℕ) :
    (fun j=>(parameters j).eval (values w n g N))=dimensions w n g:=by
  funext j
  fin_cases j <;> rfl

theorem count_term (w n g N : ℕ) : countTerm.eval (values w n g N)=NativeBoolean.Evaluation.count (n+w) g:=rfl

theorem input_term (w n g N : ℕ) : inputTerm.eval (values w n g N)=NativeBoolean.Evaluation.bank w (n+w) g:=by
  simp only [inputTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,span_term,count_term]
  rfl

theorem support_term (w n g N : ℕ) : supportTerm.eval (values w n g N)=64*(N+1)^2:=by
  simp only [supportTerm,Term.times_value,Fixed.power_value]
  rfl

theorem clock_term (C e w n g N : ℕ) : (clockTerm C e).eval (values w n g N)=C*(N+1)^e:=by
  simp only [clockTerm,Term.times_value,Fixed.power_value]
  rfl

theorem result_term (w n g N : ℕ) : resultTerm.eval (values w n g N)=NativeBoolean.Evaluation.workspace w (n+w) g:=by
  simp only [resultTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,input_term,count_term]
  rfl

theorem values_bound (w n g N : ℕ) (hn : n+w≤N) (hg : g≤N) : ∀i,values w n g N i≤N:=by
  intro i
  fin_cases i <;> dsimp [values] <;> omega

#print axioms values_bound
end Paper7.NativeArithmeticFile.Threshold.Query
