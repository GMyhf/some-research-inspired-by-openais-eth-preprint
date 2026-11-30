import Paper7.NativeBooleanEvaluationUniform

/-! The same physical evaluator also accepts arbitrary full-width public
literal words. Its only private inputs remain the original Boolean bits;
the initial bank is actually built, never supplied as word-valued advice. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeArithmeticFile.BooleanInput
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
open NativeBoolean.Evaluation

def data (w n : ℕ) (ps : List (Instruction w)) (x : Fin n→Bool) : List Bool:=
  file (count n ps.length) ps++List.ofFn x

theorem original (w n : ℕ) (ps : List (Instruction w)) (x : Fin n→Bool)
    (valid : Valid (base n) ps) :
    StateAt w (bank w n ps.length) (count n ps.length)
      (Interpreter.rows 0 (memory (data w n ps x)) (program w n ps.length))
      (run (base n) ps (NativeBoolean.bankWord n x)) := by
  let B:=base n
  let G:=ps.length
  let Q:=count n G
  let K:=bank w n G
  let D:=workspace w n G
  let m:=memory (data w n ps x)
  let first:=initializeRows w (NativeBoolean.bankSources (raw w n G) n) K
  let m':=Interpreter.rows 0 m first
  have all_loaded : view m 0 (file Q ps++List.ofFn x).length=file Q ps++List.ofFn x:=memory_view _
  obtain ⟨file_loaded,input_loaded⟩:=view_split m 0 (file Q ps) (List.ofFn x) all_loaded
  have length : (file Q ps).length=raw w n G:=file_length ..
  simp only [List.length_ofFn,Nat.zero_add,length] at input_loaded
  have input:=view_field m (raw w n G) n x input_loaded
  have file_kept : view m' 0 (file Q ps).length=file Q ps:=by
    apply (below_view m m' K 0 (file Q ps).length ?_ ?_).trans file_loaded
    · intro j hj
      exact initialize_old w (NativeBoolean.bankSources (raw w n G) n) K m j hj
    · rw [length,Nat.zero_add]
      exact Nat.le_add_right _ _
  have state:=NativeBoolean.initialized_bank w (raw w n G) n K x m le_rfl input
  have result:=executes w Q K D B 0 ps m' (NativeBoolean.bankWord n x) valid le_rfl
    (by rw [Nat.zero_add];exact Nat.le_add_right _ _) le_rfl file_kept state
  simpa only [program,rows_append] using result

theorem uniform :
    ∃C e : ℕ,∀(v : Fin 3→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∀(ps : List (Instruction (v 1))) (x : Fin (v 0)→Bool), ps.length=v 2 → Valid (base (v 0)) ps →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run evaluator.machine (evaluator.boot v (memory (data (v 1) (v 0) ps x))) t
      let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+evaluator.recordPrinter.scratch)).slot 3) z 0
      StateAt (v 1) (bank (v 1) (v 0) (v 2)) (count (v 0) (v 2)) out
        (run (base (v 0)) ps (NativeBoolean.bankWord (v 0) x)) ∧
      evaluator.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=evaluator.physical
  refine ⟨C,e,?_⟩
  intro v N bound ps x len valid
  have semantic:=original (v 1) (v 0) ps x valid
  rw [len] at semantic
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound (memory (data (v 1) (v 0) ps x))
  rw [evaluator_rows] at mem
  refine ⟨t,ht,?_,halt⟩
  rw [funext mem]
  exact semantic

#print axioms uniform
end Paper7.NativeArithmeticFile.BooleanInput
