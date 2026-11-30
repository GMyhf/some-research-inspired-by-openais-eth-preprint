import Paper7.FinitePrecisionGuardedControl

/-! Increasing an observation budget preserves an actual conditional
ordinary program, including guards on branch-local legal inverses. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu FinitePrecision

theorem Guarded.monotone {I S : Type} {raw : I→S→Base} {c d G w f}
    (hf : Guarded raw c G w f) (budget : c≤d) : Guarded raw d G w f := by
  induction hf with
  | input G w i=>exact .input G w i
  | constant G w z=>exact .constant G w z
  | add _ _ ih jh=>exact ih.add jh
  | sub _ _ ih jh=>exact ih.sub jh
  | mul _ _ ih jh=>exact ih.mul jh
  | reciprocal _ legal ih=>exact ih.reciprocal legal
  | project hw _ ih=>exact ih.project hw
  | «section» hw hc _ ih=>exact ih.section hw (hc.trans budget)
  | select hc _ g _ ih jh=>exact ih.select (hc.trans budget) g jh

#print axioms Guarded.monotone

end Paper7.CorrelatedDegree
