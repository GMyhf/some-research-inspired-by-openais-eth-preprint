import SevenFieldChronologyQuery
import NativeMeasuredSchedule

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open NativeDfsControl.Files NativeDfsActive.Direct
open Paper7.DiagonalCompose.MeasuredSchedule
open DefinitionalCNF PermissionDiagonalOrder Paper7.DiagonalFrontend

def publicSourceJob (q : SignedThree) : SourceJob :=
  ⟨⟨q.n,q.cnf,q.three⟩,q.bounded⟩

def nominalWidth (q : SignedThree) (p0 H dt : Nat) (full : Bool) :=
  (CP131.DiagonalRaw.actual q.cnf p0 H dt full).width

def chronoDescriptor (q : SignedThree) :=
  pair (signedBytes q)
    (CertificateBytes.numbers (chronology q.n (total q.cnf)).fibers ++
      CertificateBytes.numbers (chronology q.n (total q.cnf)).carrier)

/-- The configured precision is not an input field: the printer computes
it after reading and measuring the original signed CNF. -/
theorem precision_printer (p0 H dt : Nat) (full : Bool) :
    Prints signedBytes (fun q=>tally (nominalWidth q p0 H dt full)) :=
  ((fields p0 H dt full).1).reindex publicSourceJob

/-- One physical sender for the chronological Direct route, not the
separate recursive program. The constants 1 are the Direct header choice;
the nominal word precision is actually derived from the signed CNF. -/
theorem direct_query (G : SignedThree → Problem)
    (p0 H dt : Nat) (full : Bool)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (vshape : ∀ q, (G q).g.V=(q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (G q).g.H=1+(total q.cnf+2*(q.n+total q.cnf)))
    (sc : ∀ q, (G q).g.s=1)
    (dc : ∀ q, (G q).g.delta=1)
    (lc : ∀ q, (G q).g.ell=1)
    (pc : ∀ q, (G q).g.p=nominalWidth q p0 H dt full)
    (desc : ∀ q, (G q).g.descriptor=chronoDescriptor q)
    (row : Prints rawWire (fun a : Paper7.DiagonalCompose.GeometryRootABI.At G=>edgeBytes G a.1 a.2.val)) :
    Prints signedBytes (fun q=>(G q).source) := by
  have one : Prints signedBytes (fun _=>tally 1) := constant signedBytes (tally 1)
  exact native_query G es vshape hshape
    (one.congr (fun q=>congrArg tally (sc q).symm))
    (one.congr (fun q=>congrArg tally (dc q).symm))
    ((precision_printer p0 H dt full).congr (fun q=>congrArg tally (pc q).symm))
    (one.congr (fun q=>congrArg tally (lc q).symm)) row desc

#print axioms precision_printer
#print axioms direct_query
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical