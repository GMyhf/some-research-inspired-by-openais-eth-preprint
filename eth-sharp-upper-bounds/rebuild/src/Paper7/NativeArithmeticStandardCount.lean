import Paper7.NativeBooleanStandardCounts
import Paper7.NativeArithmeticClosedPhysical

/-! One fixed standard #P function answers every closed arithmetic
weight query. The answer retains both the full unsigned sum and its
original residue word. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open FinitePrecision ReductionLanguages NativeBoolean
open scoped BigOperators

theorem standard_weighted : ∃f : Input→ℕ,SharpP f ∧ ∃C e : ℕ,
    ∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
      n+w≤N → ps.length≤N → Valid (Evaluation.base (n+w)) ps →
      ∀g : (Fin n→Bool)→Word w,(∀x y,value w n ps x y=g x) →
        f (BinaryCode.query (closedDescription C e w n ps N))=∑x,(g x).val ∧
        (f (BinaryCode.query (closedDescription C e w n ps N)):Word w)=∑x,g x:=by
  obtain ⟨f,sharp,checked⟩:=StandardCount.sharp_original
  obtain ⟨C,e,weighted⟩:=weighted_closed
  refine ⟨f,sharp,C,e,?_⟩
  intro w n ps N hn hg legal g means
  have counted:=checked (closedDescription C e w n ps N) rfl (closed_valid C e w n ps N)
  change f (BinaryCode.query (closedDescription C e w n ps N))=closedCount C e w n ps N at counted
  rw [counted]
  exact weighted w n ps N hn hg legal g means

theorem standard_query_length (C e : ℕ) : ∃A d : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N → ps.length≤N → (BinaryCode.query (closedDescription C e w n ps N)).1≤A*(N+1)^d:=by
  obtain ⟨A,d,bound⟩:=closed_length C e
  refine ⟨7*A,d,?_⟩
  intro w n ps N hn hg
  have h:=Nat.mul_le_mul_left 7 (bound w n ps N hn hg)
  change (closedDescription C e w n ps N).write.length*7≤(7*A)*(N+1)^d
  simpa only [Nat.mul_comm _ 7,Nat.mul_assoc] using h

#print axioms standard_weighted
#print axioms standard_query_length
end Paper7.NativeArithmeticFile.Threshold.Query
