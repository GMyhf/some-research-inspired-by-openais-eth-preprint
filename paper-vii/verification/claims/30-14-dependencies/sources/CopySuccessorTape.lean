import CertifiedFiberResult
import CertificateCurrentTape

noncomputable section
namespace Paper7.DiagonalFrontend.CopySuccessorTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open DefinitionalCNF PermissionDiagonalOrder CNFCloning
open Paper7.DiagonalCompose.MeasuredEdges

structure CopyJob where
  q : SignedThree
  c : List Nat
  simple : c.Nodup
  fit : ∀ k∈c, k < total q.cnf
  current : Fin c.length

def currentOrdinal (a : CopyJob) : Fin (total a.q.cnf) :=
  ⟨a.c[a.current],a.fit _ (List.getElem_mem a.current.isLt)⟩
def located (a : CopyJob) : Inverse.Locate := ⟨a.q,currentOrdinal a⟩
def owner (a : CopyJob) : Fin a.q.n :=
  CNFCloning.owner a.q.cnf (Inverse.target (located a))
def dest (a : CopyJob) : CertifiedFiberTape.Job :=
  ⟨a.q,a.c,a.fit,owner a,a.current.val+1⟩

def raw (a : CopyJob) : Word :=
  pair (pair a.q.toSigned.raw (CertificateBytes.numbers a.c)) (tally a.c[a.current])

/-- Given the physical clone's serial and explicit fiber certificate,
read the owner from the original CNF and recover the lower cutoff via
the unique actual certificate occurrence. No owner/cutoff advice. -/
theorem copy_successor : Num raw (CertifiedFiberTape.result ∘ dest) := by
  have ownReq : Prints raw (Inverse.request ∘ located) :=
    (copy raw).first.first.both (copy raw).second
  have ofile : Num raw (fun a=>(owner a).val) :=
    ownReq.then_ (RawOwnerTape.original_owner.reindex located)
  let cur (a : CopyJob) : CertificateCurrentTape.Job := ⟨a.c,a.simple,a.current⟩
  have lowReq : Prints raw (CertificateCurrentTape.src ∘ cur) :=
    (copy raw).first.second.both (copy raw).second
  have lower := lowReq.then_ (CertificateCurrentTape.lower_file.reindex cur)
  have handoff : Prints raw (CertifiedFiberTape.raw ∘ dest) :=
    (copy raw).first.both (ofile.both lower)
  exact handoff.then_ (CertifiedFiberTape.successor_id.reindex dest)

structure RootJob where
  q : SignedThree
  c : List Nat
  fit : ∀ k∈c, k < total q.cnf
  root : Fin q.n

def rootSrc (a : RootJob) : Word :=
  pair (pair a.q.toSigned.raw (CertificateBytes.numbers a.c)) (tally a.root.val)

def rootDest (a : RootJob) : CertifiedFiberTape.Job :=
  ⟨a.q,a.c,a.fit,a.root,0⟩

theorem root_successor : Num rootSrc (CertifiedFiberTape.result ∘ rootDest) := by
  have handoff : Prints rootSrc (CertifiedFiberTape.raw ∘ rootDest) :=
    (copy rootSrc).first.both ((copy rootSrc).second.both (constant rootSrc []))
  exact handoff.then_ (CertifiedFiberTape.successor_id.reindex rootDest)

#print axioms root_successor

#print axioms copy_successor
end Paper7.DiagonalFrontend.CopySuccessorTape

