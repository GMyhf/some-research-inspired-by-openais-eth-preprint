import MeasuredInverseFile
import CertificateTapeLookup

namespace Paper7.DiagonalFrontend.RawOwnerTape
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open Paper7.DiagonalCompose.MeasuredEdges

/-- Owner of literal serial k read from the actual signed source.
No side table of occurrence owners appears on the input. -/
theorem original_owner : Num Inverse.request
    (fun a=> (CNFCloning.owner a.1.cnf (Inverse.target a)).val) := by
  let selected (a : Inverse.Locate) := literalAt a.1 (Inverse.target a)
  have input : Prints Inverse.request (GlobalLayout.CNFPorts.litFile ∘ selected) :=
    Inverse.original_literal_locator.congr
      (fun a=>(byteABIs a.1 (Inverse.target a)).symm)
  exact input.then_ (GlobalLayout.CNFPorts.owner.reindex selected)

structure Job where
  q : SignedThree
  c : List Nat
  fit : ∀ k∈c, k<total q.cnf
  ordinal : Fin c.length

def Job.onWire (a : Job) : Word :=
  pair (pair a.q.toSigned.raw (CertificateBytes.numbers a.c)) (tally a.ordinal.val)

def Job.number (a : Job) : Fin (total a.q.cnf) :=
  ⟨a.c[a.ordinal], a.fit _ (List.getElem_mem a.ordinal.isLt)⟩
def Job.original (a : Job) : Inverse.Locate := ⟨a.q,a.number⟩
def Job.record (a : Job) : CertificateTapeLookup.Record := ⟨a.c,a.ordinal⟩

/-- Read the certificate record physically, then locate that literal in
the raw CNF and decode its real owner.  This composes two actual ordinary
transducers, neither precomputes a lookup table. -/
theorem certified_owner : Num Job.onWire
    (fun a=>(CNFCloning.owner a.q.cnf (Inverse.target a.original)).val) := by
  have certificateRead : Prints Job.onWire (CertificateTapeLookup.recordSrc ∘ Job.record) :=
    (copy Job.onWire).first.second.both (copy Job.onWire).second
  have idx := certificateRead.then_ (CertificateTapeLookup.record_value.reindex Job.record)
  have query : Prints Job.onWire (Inverse.request ∘ Job.original) :=
    (copy Job.onWire).first.first.both idx
  exact query.then_ (original_owner.reindex Job.original)

#print axioms original_owner
#print axioms certified_owner
end Paper7.DiagonalFrontend.RawOwnerTape

