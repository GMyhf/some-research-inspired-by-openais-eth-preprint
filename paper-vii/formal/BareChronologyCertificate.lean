import ActualOldRowBits
import CertificateBytes
import Paper7.NativeValueMenuLoop
import Paper7.NativeValueTotalFile

namespace Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalFrontend CertificateBytes FullCloneCertificate
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive.Direct
open DefinitionalCNF PermissionDiagonalOrder

/-- Actual ordered unary range with no input certificate or choice oracle. -/
theorem rangeBytes {A : Type} (raw : A → Word) (n : A → Nat)
    (count : Prints raw (fun a=>tally (n a))) :
    Prints raw (fun a=>numbers (List.range (n a))) := by
  let src := fun q : (a:A) × Fin (n a) => pair (raw q.1) (tally q.2.val)
  let row := fun (_ : A) (j : Nat) => tally j ++ [false]
  have one : Computes src (fun q=>row q.1 q.2.val) :=
    ((copy src).second.append (constant src [false])).computes
  exact Capped.totalize (collected raw n row count one)

def chronology (n h : Nat) : Certificate := ⟨List.range h,List.range (n+h)⟩

theorem chronology_legal (k : Nat) : CertifiedCloneOrder.legal k (List.range k)=true := by
  apply (CertifiedCloneOrder.checks _ _).2
  exact ⟨List.length_range,List.nodup_range,fun _ hi=>List.mem_range.mp hi,fun _ hi=>hi⟩

theorem chronology_accepted (n : Nat) (F : ChronologicalClone.Raw) :
    FullCloneCertificate.accepted n F (chronology n (NativeSeatCoordinates.oldRecords F).length) = true := by
  exact (FullCloneCertificate.accepted_iff _ _ _).2 ⟨chronology_legal _,chronology_legal _⟩

theorem bare_chronology_bytes :
    Prints Signed.raw (fun q=>
      numbers (chronology q.n (total q.cnf)).fibers ++ numbers (chronology q.n (total q.cnf)).carrier) := by
  have cn : Prints Signed.raw (fun q=>tally q.n) := measureField 0
  have ch : Prints Signed.raw (fun q=>tally (total q.cnf)) := measureField 2
  exact (rangeBytes Signed.raw (fun q=>total q.cnf) ch).append
    (rangeBytes Signed.raw (fun q=>q.n+total q.cnf) (cn.tallyAdd ch))

#print axioms rangeBytes
#print axioms chronology_accepted
#print axioms bare_chronology_bytes
end Paper7.DiagonalCompose.MeasuredEdges
