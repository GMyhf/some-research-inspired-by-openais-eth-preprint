import Paper7.AlgebraNativeArithmeticSyntax
import Paper7.FinitePrecisionControlledCells

/-! The actual private native grammar embeds without new instructions
in the finite-word receiver model used by the correlated rank theorem. -/

namespace Paper7.CorrelatedDegree

variable {I S : Type} {raw : I→S→ℤ} {L w f}

theorem promise_controlled (h : PromisePrecision.Program raw L w f) (c : ℕ) : Controlled raw c L w f := by
  induction h with
  | input w i=>exact .input w i
  | constant L w z=>exact .constant L w z
  | add _ _ ih jh=>exact ih.add jh
  | sub _ _ ih jh=>exact ih.sub jh
  | mul _ _ ih jh=>exact ih.mul jh
  | reciprocal _ legal ih=>exact ih.reciprocal legal
  | project hw _ ih=>exact ih.project hw
  | keep a _ ih=>exact ih.keep a
  | quotient hb _ legal ih=>exact ih.quotient hb legal

theorem native_controlled (h : NativePrograms.PrivateProgram raw L w f) : Controlled raw 0 L w f :=
  promise_controlled h.promise 0

#print axioms native_controlled

end Paper7.CorrelatedDegree
