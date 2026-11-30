import Paper7.NativeBinarySelectTemplate

/-! Four fixed operation alternatives share the same public opcode
field, whose actual bits are read by the ordinary row evaluator. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def four {α : Type} (a b c d : α) : ℕ→α
  | 0=>a | 1=>b | 2=>c | _+3=>d

def select4Template (w a b c d flags dest : Term k) : Family k:=
  .seq (zeroTemplate w dest)
  (.seq (selectStageTemplate w a flags dest (.constant 0))
  (.seq (selectStageTemplate w b flags dest (.constant 1))
  (.seq (selectStageTemplate w c flags dest (.constant 2))
    (selectStageTemplate w d flags dest (.constant 3)))))

theorem select4_template (w a b c d flags dest : Term k) (v : Fin k→ℕ) :
    (select4Template w a b c d flags dest).rows v=
      selectRows (w.eval v) 4 (four (a.eval v) (b.eval v) (c.eval v) (d.eval v)) (flags.eval v) (dest.eval v) := by
  simp only [select4Template,Family.rows,zero_template,select_stage_template,Term.eval,
    selectRows,four,selectStage,List.append_assoc]

#print axioms select4_template
end Paper7.NativeBinary
