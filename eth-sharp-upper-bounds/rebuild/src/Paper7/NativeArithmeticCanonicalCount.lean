import Paper7.NativeArithmeticStandardCount
import Paper7.CircuitLanguageCountReduction

/-! The counting target may be any genuine canonical Boolean-circuit
SAT count oracle. At width one the actual file's addition/subtraction
gates are XOR and its multiplication gates are AND. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open FinitePrecision ReductionLanguages NativeBoolean CircuitLanguages CircuitLanguages.Preparation
open scoped BigOperators

theorem canonical_weighted (f : Input→ℕ) (canonical : CountCompiler.IsCount f):
    ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
      n+w≤N → ps.length≤N → Valid (Evaluation.base (n+w)) ps →
      ∀g : (Fin n→Bool)→Word w,(∀x y,value w n ps x y=g x) →
        f (BinaryCode.query (closedDescription C e w n ps N))=∑x,(g x).val ∧
        (f (BinaryCode.query (closedDescription C e w n ps N)):Word w)=∑x,g x:=by
  obtain ⟨C,e,weighted⟩:=weighted_closed
  refine ⟨C,e,?_⟩
  intro w n ps N hn hg legal g means
  have original:=canonical (closedDescription C e w n ps N) rfl (closed_valid C e w n ps N)
  change f (BinaryCode.query (closedDescription C e w n ps N))=
    CountCompiler.BooleanDAG.count (n+w) (closedDescription C e w n ps N).body at original
  have card : CountCompiler.BooleanDAG.count (n+w) (closedDescription C e w n ps N).body=
      closedCount C e w n ps N:=by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x=>(CountCompiler.BooleanDAG.semantic (n+w) _ x).symm)
  rw [original,card]
  exact weighted w n ps N hn hg legal g means

#print axioms canonical_weighted
end Paper7.NativeArithmeticFile.Threshold.Query
