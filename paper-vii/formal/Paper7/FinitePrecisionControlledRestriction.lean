import Paper7.FinitePrecisionControlledProgram

/-! Restricting a sender domain retains the exact typed code and every
creation section, bounded selection and legal quotient. -/

namespace Paper7.CorrelatedDegree

open FinitePrecision

variable {I S T : Type} {raw : I→S→ℤ} {c L w f}

theorem Controlled.restrict (hf : Controlled raw c L w f) (g : T→S) :
    Controlled (fun i t=>raw i (g t)) c L w (fun t=>f (g t)) := by
  induction hf with
  | input w i=>exact .input w i
  | constant L w z=>exact .constant L w z
  | add _ _ ih jh=>exact ih.add jh
  | sub _ _ ih jh=>exact ih.sub jh
  | mul _ _ ih jh=>exact ih.mul jh
  | reciprocal _ legal ih=>exact ih.reciprocal (fun t=>legal (g t))
  | project hw _ ih=>exact ih.project hw
  | «section» hw hc _ ih=>exact ih.section hw hc
  | select hc _ paths _ ih jh=>exact ih.select hc (fun b t=>paths b (g t)) jh
  | keep a _ ih=>exact ih.keep a
  | quotient hb _ legal ih=>exact ih.quotient hb (fun t=>legal (g t))

#print axioms Controlled.restrict

end Paper7.CorrelatedDegree
