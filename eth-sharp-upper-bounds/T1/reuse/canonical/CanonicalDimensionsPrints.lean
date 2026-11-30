import CanonicalRowsPrints

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files

/-- Single concrete producer for both dimensions and preserved canonical
row bits, normalized to origin. The row data remain upstream-framed:
this is not the CP74 incidence-record format yet. -/
theorem prints_dimensions_and_body :
    Prints (fun a : Nat × Rows => source a.1 a.2)
      (fun a => pair (tally a.1) (pair (tally a.2.length) (body a.2))) :=
  prints_declared_count.both (prints_row_count.both prints_declared_and_body.second)

#print axioms prints_dimensions_and_body
end SharpUpper.Canonical.Physical.CPCursor
