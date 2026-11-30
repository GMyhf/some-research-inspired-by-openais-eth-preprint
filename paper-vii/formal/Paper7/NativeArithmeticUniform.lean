import Paper7.NativeArithmeticTemplate
import Paper7.WordMultiTapeUniformFamily

/-! A single actual polynomial-time bit machine evaluates arbitrary
valid modular arithmetic files. Input dimensions are the unary width,
initial-register count and instruction count. The complete file and
initial word bits occupy the real data tape. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeArithmeticFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def total (v : Fin 3→ℕ):=v 1+v 2
def bank (v : Fin 3→ℕ):=v 2*span (v 0) (total v)
def workspace (v : Fin 3→ℕ):=bank v+total v*v 0

@[irreducible] def interpreter : Family 3:=
  let w:Term 3:=.var 0
  let initial:Term 3:=.var 1
  let n:Term 3:=.var 2
  let count:=initial.plus n
  let bank:=n.times (spanTerm w count)
  let workspace:=bank.plus (count.times w)
  codeTemplate w count bank workspace n (.constant 0) initial

theorem interpreter_rows (v : Fin 3→ℕ) :
    interpreter.rows v=codeRows (v 0) (total v) (bank v) (workspace v) (v 2) 0 (v 1) := by
  rw [interpreter,code_template]
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,span_term,total,bank,workspace]

theorem uniform :
    ∃C e : ℕ,∀(v : Fin 3→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∀(ps : List (Instruction (v 0))) (m : ℤ→Bool) (s : ℕ→Word (v 0)),
      ps.length=v 2 → Valid (v 1) ps →
      view m 0 (file (total v) ps).length=file (total v) ps → StateAt (v 0) (bank v) (v 1) m s →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run interpreter.machine (interpreter.boot v m) t
      let memory:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+interpreter.recordPrinter.scratch)).slot 3) z 0
      StateAt (v 0) (bank v) (total v) memory (run (v 1) ps s) ∧
      interpreter.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=interpreter.physical
  refine ⟨C,e,?_⟩
  intro v N bound ps m s len valid loaded state
  have semantic:=executes (v 0) (total v) (bank v) (workspace v) (v 1) 0 ps m s valid
    (by rw [len];exact le_rfl) (by rw [len,Nat.zero_add];exact le_rfl) le_rfl loaded state
  rw [len] at semantic
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound m
  rw [interpreter_rows] at mem
  refine ⟨t,ht,?_,halt⟩
  have eq:=funext mem
  rw [eq]
  exact semantic

#print axioms uniform
end Paper7.NativeArithmeticFile
