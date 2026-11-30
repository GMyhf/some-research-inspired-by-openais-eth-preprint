import CanonicalRagged
import Paper7.NativeDfsUnaryRecordList

namespace SharpUpper.Canonical
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages.Preparation

/-- Reads the unary field from the actual normalized CP74 source tape. -/
theorem prints_declared_count :
    Prints (fun a : Nat × Rows => source a.1 a.2) (fun a => tally a.1) := by
  exact unaryHead (fun a : Nat × Rows => a.1) (fun a => encodeList (encodeList unary) a.2)

/-- The same printed word leaves a reusable copy of the exact framed body. -/
theorem prints_declared_and_body :
    Prints (fun a : Nat × Rows => source a.1 a.2)
      (fun a => pair (tally a.1) (encodeList (encodeList unary) a.2)) := by
  exact unarySplit (fun a : Nat × Rows => a.1) (fun a => encodeList (encodeList unary) a.2)

#print axioms prints_declared_count
#print axioms prints_declared_and_body
end SharpUpper.Canonical
