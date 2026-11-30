import Paper7.NativeBooleanEvaluation
import Paper7.NativeBinaryInitializeTemplate
import Paper7.NativeArithmeticTemplate
import Paper7.WordMultiTapeUniformFamily
import Paper7.NativeBinaryMemory

/-! One fixed ordinary bit machine evaluates every legal original
arithmetic program from its actual n Boolean literals. All register
initialization, public code generation, arithmetic, and halting are
included. The supplied arithmetic file is the rectangular transcription. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeBoolean.Evaluation
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
open NativeArithmeticFile

@[irreducible] def evaluator : Family 3:=
  let n:Term 3:=.var 0
  let w:Term 3:=.var 1
  let g:Term 3:=.var 2
  let b:=(Term.constant 18).times (n.plus (.constant 1))
  let q:=b.plus g
  let raw:=g.times (spanTerm w q)
  let bank:=raw.plus n
  let workspace:=bank.plus (q.times w)
  .seq (bankTemplate n w raw bank) (codeTemplate w q bank workspace g (.constant 0) b)

theorem evaluator_rows (v : Fin 3→ℕ) : evaluator.rows v=program (v 1) (v 0) (v 2) := by
  rw [evaluator,Family.rows,bank_template,code_template]
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,span_term,program,base,count,raw,bank,workspace]

def data (w n : ℕ) (ps : List Op) (x : Fin n→Bool) : List Bool:=
  file (count n ps.length) (absolute w (base n) ps)++List.ofFn x

theorem original_data (w n : ℕ) (ps : List Op) (x : Fin n→Bool)
    (valid : NativeBoolean.Valid (base n) ps) :
    view (Interpreter.rows 0 (memory (data w n ps x)) (program w n ps.length))
      (bank w n ps.length+(count n ps.length-1)*w) w=
      encode w (NativeBoolean.run ps (initial (R:=Word w) (inputPorts n) x) 0) := by
  let fs:=file (count n ps.length) (absolute w (base n) ps)
  let m:=memory (data w n ps x)
  have all_loaded : view m 0 (fs++List.ofFn x).length=fs++List.ofFn x:=memory_view _
  obtain ⟨file_loaded,input_loaded⟩:=view_split m 0 fs (List.ofFn x) all_loaded
  have length : fs.length=raw w n ps.length:=by rw [file_length,absolute_length];rfl
  simp only [List.length_ofFn,Nat.zero_add,length] at input_loaded
  exact original w n ps x m valid file_loaded (view_field m (raw w n ps.length) n x input_loaded)

theorem uniform :
    ∃C e : ℕ,∀(v : Fin 3→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∀(ps : List Op) (x : Fin (v 0)→Bool), ps.length=v 2 → NativeBoolean.Valid (base (v 0)) ps →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run evaluator.machine (evaluator.boot v (memory (data (v 1) (v 0) ps x))) t
      let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+evaluator.recordPrinter.scratch)).slot 3) z 0
      view out (bank (v 1) (v 0) (v 2)+(count (v 0) (v 2)-1)*v 1) (v 1)=
        encode (v 1) (NativeBoolean.run ps (initial (R:=Word (v 1)) (inputPorts (v 0)) x) 0) ∧
      evaluator.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=evaluator.physical
  refine ⟨C,e,?_⟩
  intro v N bound ps x len valid
  have semantic:=original_data (v 1) (v 0) ps x valid
  rw [len] at semantic
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound (memory (data (v 1) (v 0) ps x))
  rw [evaluator_rows] at mem
  refine ⟨t,ht,?_,halt⟩
  rw [funext mem]
  exact semantic

#print axioms uniform
end Paper7.NativeBoolean.Evaluation
