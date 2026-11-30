import BareChronologyCertificate
import CopySuccessorTape
import Paper7.NativeDfsComparedFields

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open NativeDfsControl.Files NativeValueOracle NativeDfsActive.Direct
open DefinitionalCNF PermissionDiagonalOrder Paper7.DiagonalFrontend

structure CloneRequest where
  q : SignedThree
  i : Fin (q.n+total q.cnf)

def raw (a : CloneRequest) : Word := pair a.q.toSigned.raw (tally a.i.val)
def isRoot (a : CloneRequest) : Bool := decide (a.i.val<a.q.n)
def fibers (a : CloneRequest) := List.range (total a.q.cnf)
theorem fits (a : CloneRequest) : ∀ j∈fibers a, j<total a.q.cnf :=
  fun _ h => List.mem_range.mp h

def rootJob (a : {a : CloneRequest // isRoot a=true}) : CopySuccessorTape.RootJob :=
  ⟨a.val.q,fibers a.val,fits a.val,⟨a.val.i.val,of_decide_eq_true a.property⟩⟩
def copyJob (a : {a : CloneRequest // isRoot a=false}) : CopySuccessorTape.CopyJob :=
  ⟨a.val.q,fibers a.val,List.nodup_range,fits a.val,⟨a.val.i.val-a.val.q.n,by
    have h := a.val.i.isLt
    have hn : ¬a.val.i.val < a.val.q.n := of_decide_eq_false a.property
    rw [fibers,List.length_range]
    omega⟩⟩
def next (a : CloneRequest) : Nat :=
  if h : isRoot a=true then CertifiedFiberTape.result (CopySuccessorTape.rootDest (rootJob ⟨a,h⟩))
  else CertifiedFiberTape.result (CopySuccessorTape.dest (copyJob ⟨a,Bool.eq_false_iff.mpr h⟩))

theorem successor : Prints raw (fun a=>tally (next a)) := by
  have f : Prints raw (fun a=>CertificateBytes.numbers (fibers a)) :=
    (copy raw).first.then_ ((rangeBytes Signed.raw (fun a=>total a.cnf) (measureField 2)).reindex (fun a : CloneRequest=>a.q.toSigned))
  have n : Prints raw (fun a=>tally a.q.n) :=
    (copy raw).first.then_ ((measureField 0).reindex (fun a : CloneRequest=>a.q.toSigned))
  have i : Prints raw (fun a=>tally a.i.val) := (copy raw).second
  have tagged : Prints raw (fun a=>[isRoot a]) := by
    apply (i.both n).then_
    simpa only [tally,List.length_replicate,isRoot] using lessThan (fun a : CloneRequest=>tally a.i.val) (fun a=>tally a.q.n)
  apply chooseOn raw _ isRoot tagged
  · let s := raw ∘ (Subtype.val : {a : CloneRequest // isRoot a=true} → CloneRequest)
    have req : Prints s (CopySuccessorTape.rootSrc ∘ rootJob) :=
      (((copy raw).first.both f).both i).reindex Subtype.val
    exact (req.then_ (CopySuccessorTape.root_successor.reindex rootJob)).congr
      (fun a=>by change _ = tally (next a.val); rw [next,dif_pos a.property]; rfl)
  · let s := raw ∘ (Subtype.val : {a : CloneRequest // isRoot a=false} → CloneRequest)
    have req : Prints s (CopySuccessorTape.raw ∘ copyJob) := by
      apply ((((copy raw).first.both f).both (NativePublicNumbers.sub raw _ _ i n)).reindex Subtype.val).congr
      intro a
      simp [Function.comp_apply,CopySuccessorTape.raw,copyJob,fibers]
    exact (req.then_ (CopySuccessorTape.copy_successor.reindex copyJob)).congr
      (fun a=>by change _ = tally (next a.val); rw [next,dif_neg (Bool.eq_false_iff.mp a.property)]; rfl)

#print axioms successor
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical