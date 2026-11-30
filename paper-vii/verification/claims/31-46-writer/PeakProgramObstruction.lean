import Paper7.FinitePrecisionPromiseStages

/-! Candidate against the actual native permission semantics: this uses
the quotient constructor, not `Program.keep` or an oversized unused cap. -/
namespace CP131.PeakWriter
open Paper7 Paper7.FinitePrecision Paper7.PromisePrecision

theorem actual_zero_quotient {I S : Type} (raw : I → S → Int) (a w : Nat) :
    Program raw [a] w (fun _ => 0) := by
  have candidate := Program.quotient (raw := raw) (L := []) (w := w) (a := a) (b := a)
    (Nat.le_refl a) (Program.constant [] (a+w) 0) (by intro s; simp)
  simpa [publicShift] using candidate

#print axioms actual_zero_quotient
end CP131.PeakWriter
