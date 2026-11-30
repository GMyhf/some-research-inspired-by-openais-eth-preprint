import T2PhysicalGate
import SharpFixedCanonicalDispatch
import CanonicalRowsPrints

set_option autoImplicit false
namespace SharpETH.Ordinary
open Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open SharpETH.Fixed.CanonicalDispatch

/-- One physical ordinary dispatcher for every canonical input. Its
branching depends on the actual input bytes, so the two fixed routines
are selected without any input-dependent choice of machine. -/
theorem canonical_total_selected_run (sparse dense : Routine) :
    ∃ Z : Routine, ∃ A a B b : Nat, ∀ (i : Input) (y : Word) (t W : Nat),
      (if totalSparse i.n i.rows.length then sparse else dense).takes (src i) y t W →
      let P := A*((src i).length+1)^a
      let Q := B*((src i).length+1)^b
      ∃ u ≤ P+1+Q+t, Z.takes (src i) y u (max P (Q+W)) := by
  let read := fun i : Input => (i.n,i.rows)
  exact total_selected_run src Input.n (fun i => i.rows.length)
    (SharpUpper.Canonical.prints_declared_count.reindex read)
    (SharpUpper.Canonical.Physical.CPCursor.prints_row_count.reindex read) sparse dense

#print axioms canonical_total_selected_run
end SharpETH.Ordinary

