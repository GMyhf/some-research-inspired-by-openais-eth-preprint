import MeasuredRowInputs

namespace Paper7.DiagonalCompose.MeasuredEdges
open NativeDfsActive.Direct NativeDfsControl.Files
open Paper7.DiagonalCompose.GeometryRootABI
open DefinitionalCNF PermissionDiagonalOrder

theorem slotId (h : Signed → Problem) :
    Prints (request Signed.raw) (fun a : At h => tally (1 + a.2.val / 2)) := by
  apply (ordinalHalf h).successor.congr
  intro a
  rw [Nat.add_comm]

theorem originalEvenCloneId (h : Signed → Problem) :
    Prints (request Signed.raw) (fun a : At h => tally (a.1.n + a.2.val / 2)) := by
  have raw : Prints (request Signed.raw) (fun a : At h => Signed.raw a.1) :=
    (copy (request Signed.raw)).first
  have names : Prints (request Signed.raw) (fun a : At h => tally a.1.n) :=
    raw.then_ ((measureField 0).reindex (fun a : At h => a.1))
  exact names.tallyAdd (ordinalHalf h)

/-- Only the physically nontrivial observers remain: left incidence
name and the source-polarity bit. Right IDs, tag bits, and both printed
widths are now recovered from the exact ordinal/raw measures. -/
theorem measuredRow (h : Signed → Problem)
    (vshape : ∀ q, (h q).g.V = (q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (h q).g.H = 1+(total q.cnf+2*(q.n+total q.cnf)))
    (yLaw : ∀ a : At h, ((h a.1).g.y a.2).val = 1 + a.2.val/2)
    (YLaw : ∀ a : At h, (h a.1).g.Y a.2 = decide (a.2.val % 2 = 1))
    (leftId : Prints (request Signed.raw) (fun a : At h => tally ((h a.1).g.x a.2).val))
    (flagX : Prints (request Signed.raw) (fun a : At h => [(h a.1).g.X a.2])) :
    Prints (request Signed.raw) (fun a : At h =>
      NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (h a.1).g.x (h a.1).g.y)
        (h a.1).g.Y (h a.1).g.X a.2.val) := by
  let dims := width_observers h vshape hshape
  exact row_printer Signed.raw h dims.1 dims.2 leftId
    ((slotId h).congr (fun a => congrArg tally (yLaw a).symm))
    ((ordinalParity h).congr (fun a => congrArg (fun b : Bool => [b]) (YLaw a).symm))
    flagX

#print axioms slotId
#print axioms originalEvenCloneId
#print axioms measuredRow
end Paper7.DiagonalCompose.MeasuredEdges
