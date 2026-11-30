import MeasuredCallback
import CP74CanonicalCountTrim

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Actual postprocessing for the dense output. The same machine receives
the padded word and prints the canonical minimal count. Time is additive
and workspace is bounded in input plus padded-output length, not time. -/
theorem trim_dense_output {α : Type} (src padded : α → Word) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e : Nat,
      ∀ i t W, FileCall.Returns D d (Fields.word (src i)) (Fields.word (padded i)) t W →
      let P := A*((src i).length+(padded i).length+1)^e
      ∃ u ≤ P+t, FileCall.Returns Z o (Fields.word (src i))
        (Fields.word (SharpETH.Output.countWord (SharpETH.Output.value (padded i)))) u (P+W) := by
  let both := fun i => pair (padded i) (src i)
  have post : Computes both (fun i => SharpETH.Output.countWord (SharpETH.Output.value (padded i))) :=
    (copy both).first.computes.then_ (SharpETH.PortTrim.CP74.canonical_count_printer.reindex padded).computes
  exact measured_callback (copy src).computes post D d

#print axioms trim_dense_output
end SharpETH.Ordinary

