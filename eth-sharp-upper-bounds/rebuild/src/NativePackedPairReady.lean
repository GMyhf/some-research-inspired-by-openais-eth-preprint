import NativePackedPair
import ActualPascal

namespace SharpETH.Compact.NativePackedPair
open Paper7 NativeDfsControl.Files

def Job.rawAsk (right : Bool) (j : Job) := pair
  (pair (tally j.N) (tally j.d))
  ((if right then NativePortFilter.LeftPair.rightActual else NativePortFilter.LeftPair.leftActual) j.port)

/-- The single-block decoder starts with N, d, the aligned selector
and the original native port word. The Pascal table is produced in this
same ordinary execution. In full D1, share this charged call at setup. -/
theorem measured (right : Bool) : Computes (Job.rawAsk right) (fun j=>j.block.answer) := by
  let src := copy (Job.rawAsk right)
  let n := src.first.first
  let w := src.second
  have b := n.computes.then_ (ActualPascal.produces.reindex Job.N)
  have prep : Computes (Job.rawAsk right) (Job.ask right) :=
    ((n.successor.computes).both (b.both (src.first.second.computes))).both w.computes
  exact prep.then_ (paired right)

#print axioms measured
end SharpETH.Compact.NativePackedPair
