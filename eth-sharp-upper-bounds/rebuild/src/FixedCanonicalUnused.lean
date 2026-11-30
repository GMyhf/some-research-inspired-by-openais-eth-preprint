import SharpFixedCodeNormalization
import CanonicalUnusedCount

namespace SharpETH.Fixed
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical

/-- Bind physical absence tally to the actual finite set semantics even
when raw rows/literals repeat or are in another order. -/
theorem computes_fixed_unused {α : Type} (n : α→ℕ) (rows : α→Rows)
    (F : (i : α)→Formula (Fin (n i)))
    (legal : ∀i, CodeNormalization.legal (n i) (rows i))
    (compat : ∀ i, CodeNormalization.hasDecodedRows (n i) (rows i) (legal i) (F i)) :
    Computes (fun i => source (n i) (rows i))
      (fun i => Paper7.NativeDfsControl.Files.tally (unusedCount (F i))) := by
  apply (Physical.CPCursor.computes_unused.reindex (fun i => (n i,rows i))).congr
  intro i
  change List.replicate (unused (n i) (rows i)) true =
    List.replicate (unusedCount (F i)) true
  rw [CodeNormalization.unused_of_compatible (n i) (rows i) (legal i) (F i) (compat i)]

#print axioms computes_fixed_unused
end SharpETH.Fixed
