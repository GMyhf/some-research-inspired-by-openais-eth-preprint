import Paper7.NativeArithmeticThreshold

/-! One fixed polynomial-time physical threshold verifier for all
public arithmetic files and all original independent witness bits. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeArithmeticFile.Threshold
open NativeBinary NativeBoolean.Evaluation WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

@[irreducible] def verifier : Family 3:=
  let n:Term 3:=.var 0
  let w:Term 3:=.var 1
  let g:Term 3:=.var 2
  let b:=(Term.constant 18).times (n.plus (.constant 1))
  let q:=b.plus g
  let raw:=g.times (spanTerm w q)
  let bank:=raw.plus n
  let result:=bank.plus ((q.minus (.constant 1)).times w)
  let workspace:=bank.plus (q.times w)
  .seq evaluator (lessTemplate w (raw.plus (n.minus w)) result workspace)

def dimensions (w n g : ℕ) : Fin 3→ℕ:=![n+w,w,g]

theorem verifier_rows (w n g : ℕ) : verifier.rows (dimensions w n g)=verifierRows w n g := by
  rw [verifier,Family.rows,evaluator_rows,less_template]
  simp only [Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,span_term,verifierRows,
    dimensions,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Nat.add_sub_cancel,resultCell,base,count,raw,bank,NativeBoolean.Evaluation.workspace]

theorem uniform :
    ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ), n+w≤N → ps.length≤N →
      ∀(x : Fin n→Bool) (y : Fin w→Bool), Valid (base (n+w)) ps →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run verifier.machine
        (verifier.boot (dimensions w n ps.length) (memory (BooleanInput.data w (n+w) ps (inputs x y)))) t
      R.tape ((RecordSource.Physical.Producer.rear (3+verifier.recordPrinter.scratch)).slot 3)
        (workspace w (n+w) ps.length) 0=decide (FiniteThreshold.number y<(value w n ps x y).val) ∧
      verifier.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=verifier.physical
  refine ⟨C,e,?_⟩
  intro w n ps N hw hg x y valid
  have bound : ∀i,dimensions w n ps.length i≤N:=by
    intro i
    fin_cases i
    · exact hw
    · change w≤N
      omega
    · exact hg
  obtain ⟨t,ht,mem,halt⟩:=physical (dimensions w n ps.length) N bound (memory (BooleanInput.data w (n+w) ps (inputs x y)))
  rw [verifier_rows] at mem
  refine ⟨t,ht,?_,halt⟩
  rw [mem]
  exact original w n ps x y valid

#print axioms uniform
end Paper7.NativeArithmeticFile.Threshold
