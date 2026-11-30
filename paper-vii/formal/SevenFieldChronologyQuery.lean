import ChronologyAlignedRows
import Paper7.NativeValueMenuLoop
import Paper7.NativeValueTotalFile

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle
open DefinitionalCNF PermissionDiagonalOrder Paper7.DiagonalFrontend

def signedBytes (q : SignedThree) := q.toSigned.raw
def edgeBytes (G : SignedThree → Problem) (q : SignedThree) (i : Nat) : Word :=
  NativePhysicalSlots.File.edgeRow
    (NativeGraphTrial.endpoints (G q).g.x (G q).g.y) (G q).g.Y (G q).g.X i

theorem measured_edges (G : SignedThree → Problem)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf)) :
    Prints signedBytes (fun q=>tally (G q).g.E) := by
  apply (exactUnpadded.reindex (fun a : SignedThree=>a.toSigned)).congr
  intro a
  rw [es]
  apply congrArg tally
  change 2*(total a.cnf+2*(a.n+total a.cnf))=2*total a.cnf+4*(a.n+total a.cnf)
  omega

theorem raw_incidence (G : SignedThree → Problem)
    (eCount : Prints signedBytes (fun q=>tally (G q).g.E))
    (row : Prints rawWire (fun a : At G=>edgeBytes G a.1 a.2.val)) :
    Prints signedBytes (fun q=>NativeGraphTrial.rawEdges (G q).g.x (G q).g.y (G q).g.Y (G q).g.X) := by
  exact Capped.totalize (collected signedBytes (fun q=>(G q).g.E) (edgeBytes G) eCount row.computes)

theorem raw_chronology_descriptor :
    Prints signedBytes (fun q=>pair (signedBytes q)
      (CertificateBytes.numbers (chronology q.n (total q.cnf)).fibers ++
        CertificateBytes.numbers (chronology q.n (total q.cnf)).carrier)) :=
  (copy signedBytes).both (bare_chronology_bytes.reindex (fun a : SignedThree=>a.toSigned))

theorem native_query (G : SignedThree → Problem)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (vshape : ∀ q, (G q).g.V=(q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (G q).g.H=1+(total q.cnf+2*(q.n+total q.cnf)))
    (s : Prints signedBytes (fun q=>tally (G q).g.s))
    (d : Prints signedBytes (fun q=>tally (G q).g.delta))
    (p : Prints signedBytes (fun q=>tally (G q).g.p))
    (l : Prints signedBytes (fun q=>tally (G q).g.ell))
    (row : Prints rawWire (fun a : At G=>edgeBytes G a.1 a.2.val))
    (desc : ∀ q, (G q).g.descriptor=pair (signedBytes q)
      (CertificateBytes.numbers (chronology q.n (total q.cnf)).fibers ++
        CertificateBytes.numbers (chronology q.n (total q.cnf)).carrier)) :
    Prints signedBytes (fun q=>(G q).source) := by
  have E := measured_edges G es
  have V : Prints signedBytes (fun q=>tally (G q).g.V) :=
    (exactV.reindex (fun a : SignedThree=>a.toSigned)).congr (fun a=>congrArg tally (vshape a).symm)
  have H : Prints signedBytes (fun q=>tally (G q).g.H) :=
    (exactH.reindex (fun a : SignedThree=>a.toSigned)).congr (fun a=>congrArg tally (hshape a).symm)
  apply assemble signedBytes G _ (raw_incidence G E row)
    (raw_chronology_descriptor.congr (fun a=>(desc a).symm))
  intro j
  fin_cases j
  · exact E
  · exact V
  · exact H
  · exact s
  · exact d
  · exact p
  · exact l

#print axioms measured_edges
#print axioms raw_incidence
#print axioms raw_chronology_descriptor
#print axioms native_query
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical