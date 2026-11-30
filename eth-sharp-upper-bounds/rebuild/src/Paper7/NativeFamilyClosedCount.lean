import Paper7.NativeFamilyClosedPrinter
import Paper7.NativeArithmeticCanonicalCount

/-! The canonical Boolean-DAG oracle counts exactly the genuine private
inputs of the physical row family. Its parser/tableau contributes no
additional witness choices. -/
namespace Paper7.NativeFamilyClosedQuery
open NativeBoolean NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem canonical (F:Family k) (f:Input→ℕ) (counted:CountCompiler.IsCount f):
    ∃C e:ℕ,∀(n z:Term k) (v:Fin k→ℕ) (pre:List Bool),
      f (BinaryCode.query (closed F n z C e v pre))=
        Nat.card {x:Fin (n.eval v)→Bool//
          rows 0 (NativeBinary.memory (pre++List.ofFn x)) (F.rows v) (z.eval v)=true}:=by
  obtain ⟨C,e,works⟩:=clocked F
  refine ⟨C,e,?_⟩
  intro n z v pre
  have query:=counted (closed F n z C e v pre) rfl (valid F n z C e v pre)
  rw [query]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  have physical:=works n z v pre x
  have semantic:=CountCompiler.BooleanDAG.semantic (n.eval v) (closed F n z C e v pre).body x
  rw [Evaluation.valueOne,physical] at semantic
  exact semantic.symm.trans (NativeArithmeticFile.Threshold.Query.bit_one _)

#print axioms canonical
end Paper7.NativeFamilyClosedQuery
