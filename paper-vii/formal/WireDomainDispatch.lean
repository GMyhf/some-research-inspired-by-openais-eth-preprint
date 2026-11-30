import NativeOldFieldsExact
import Paper7.NativeDfsComparedFields

namespace Paper7.DiagonalCompose.MeasuredEdges
open NativeDfsActive.Direct NativeDfsControl.Files PermissionDiagonalOrder
open Paper7.DiagonalCompose.GeometryRootABI
open Paper7.DiagonalFrontend.FrozenReferenceOrder

def rawWire {h : SignedThree → Problem} (a : At h) : Word :=
  request (fun q : SignedThree => q.toSigned.raw) a

def oldTag {h : SignedThree → Problem} (a : At h) : Bool :=
  decide (a.2.val < 2 * total a.1.cnf)

theorem oldTagFile (h : SignedThree → Problem) :
    Prints rawWire (fun a : At h => [oldTag a]) := by
  have ix : Prints rawWire (fun a : At h => tally a.2.val) := (copy rawWire).second
  have raw : Prints rawWire (fun a : At h => a.1.toSigned.raw) := (copy rawWire).first
  have hits : Prints rawWire (fun a : At h => tally (total a.1.cnf)) :=
    raw.then_ ((measureField 2).reindex (fun a : At h => a.1.toSigned))
  have twice := NativePublicNumbers.scale rawWire 2 (fun a : At h => total a.1.cnf) hits
  apply (ix.both twice).then_
  simpa only [tally,List.length_replicate,oldTag] using
    lessThan (fun a : At h => tally a.2.val) (fun a => tally (2 * total a.1.cnf))

/-- Compile exact domain-separated original and cycle printers into one
actual binary ordinary dispatcher. Invalid old positions are not fed to
the correctness premise; the underlying total clocks remain charged. -/
theorem joinCycle (h : SignedThree → Problem)
    (order : ∀ q, NativeRowsAgreement q.cnf (h q).g)
    (leftCycle : Prints
      (rawWire ∘ Subtype.val (p := fun a : At h => oldTag a=false))
      (fun a => tally ((h a.val.1).g.x a.val.2).val))
    (XCycle : Prints
      (rawWire ∘ Subtype.val (p := fun a : At h => oldTag a=false))
      (fun a => [(h a.val.1).g.X a.val.2])) :
    Prints rawWire (fun a : At h => tally ((h a.1).g.x a.2).val) ∧
    Prints rawWire (fun a : At h => [(h a.1).g.X a.2]) := by
  let old := fun a : {a : At h // oldTag a=true} =>
    (⟨a.val,of_decide_eq_true a.property⟩ : OldWire h)
  have known := actualOriginalFields h order
  constructor
  · exact chooseOn rawWire _ oldTag (oldTagFile h) (known.1.reindex old) leftCycle
  · exact chooseOn rawWire _ oldTag (oldTagFile h) (known.2.reindex old) XCycle

#print axioms oldTagFile
#print axioms joinCycle
end Paper7.DiagonalCompose.MeasuredEdges
