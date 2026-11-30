import Paper7.NativeBinaryGateExecution

/-! The complete arithmetic instruction is generated from its public
width, bank size, and addresses by one fixed finite template. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def leftTerm (w count d : Term k):=selectedTerm d w count
def rightBaseTerm (w count d : Term k):=(leftTerm w count d).plus w
def rightTerm (w count d : Term k):=selectedTerm (rightBaseTerm w count d) w count
def computeBaseTerm (w count d : Term k):=(rightTerm w count d).plus w
def callOutputTerm (w d : Term k):=selectedTerm (arithmeticEndTerm w d) w (.constant 4)
def gateOutputTerm (w count d : Term k):=callOutputTerm w (computeBaseTerm w count d)

theorem left_term (w count d : Term k) (v : Fin k→ℕ) :
    (leftTerm w count d).eval v=leftOutput (w.eval v) (count.eval v) (d.eval v):=selected_term ..
theorem right_base_term (w count d : Term k) (v : Fin k→ℕ) :
    (rightBaseTerm w count d).eval v=rightBase (w.eval v) (count.eval v) (d.eval v):=by
  simp only [rightBaseTerm,Term.plus,Term.eval,Bin.eval,left_term];rfl
theorem right_term (w count d : Term k) (v : Fin k→ℕ) :
    (rightTerm w count d).eval v=rightOutput (w.eval v) (count.eval v) (d.eval v):=by
  rw [rightTerm,selected_term,right_base_term];rfl
theorem compute_base_term (w count d : Term k) (v : Fin k→ℕ) :
    (computeBaseTerm w count d).eval v=computeBase (w.eval v) (count.eval v) (d.eval v):=by
  simp only [computeBaseTerm,Term.plus,Term.eval,Bin.eval,right_term];rfl
theorem call_output_term (w d : Term k) (v : Fin k→ℕ) :
    (callOutputTerm w d).eval v=callOutput (w.eval v) (d.eval v):=by
  rw [callOutputTerm,selected_term,arithmetic_end_term];rfl
theorem gate_output_term (w count d : Term k) (v : Fin k→ℕ) :
    (gateOutputTerm w count d).eval v=gateOutput (w.eval v) (count.eval v) (d.eval v):=by
  rw [gateOutputTerm,call_output_term,compute_base_term];rfl

def instructionTemplate (w count bank af bf literal flags d dest : Term k) : Family k:=
  let source:=(bank.up).plus ((Term.var (Fin.last k)).times w.up)
  .seq (selectTemplate w count source af d)
  (.seq (selectTemplate w count source bf (rightBaseTerm w count d))
  (.seq (callTemplate w (leftTerm w count d) (rightTerm w count d) literal flags (computeBaseTerm w count d))
    (copyTemplate w (gateOutputTerm w count d) dest)))

theorem instruction_template (w count bank af bf literal flags d dest : Term k) (v : Fin k→ℕ) :
    (instructionTemplate w count bank af bf literal flags d dest).rows v=
      gateRows (w.eval v) (count.eval v) (bank.eval v) (af.eval v) (bf.eval v)
        (literal.eval v) (flags.eval v) (d.eval v) (dest.eval v) := by
  simp only [instructionTemplate,Family.rows,select_template,call_template,copy_template,left_term,right_base_term,
    right_term,compute_base_term,gate_output_term,Term.plus,Term.eval,Bin.eval,Term.times_value,
    Term.lifted,extend,Fin.lastCases_last]
  simp only [gateRows,List.append_assoc]

#print axioms instruction_template
end Paper7.NativeBinary
