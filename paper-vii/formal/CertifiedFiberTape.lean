import RawOwnerTape
import FiberLeastTape

noncomputable section
namespace Paper7.DiagonalFrontend.CertifiedFiberTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform Numbers
open Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF PermissionDiagonalOrder CNFCloning

structure Job where
  q : SignedThree
  c : List Nat
  fit : ∀ k∈c, k<total q.cnf
  wanted : Fin q.n
  lower : Nat

def h (z : Job) : Nat := z.c.length
def raw (z : Job) : Word :=
  pair (pair z.q.toSigned.raw (CertificateBytes.numbers z.c))
    (pair (tally z.wanted.val) (tally z.lower))

def reader (z : FiberMatchTape.Inside h) : RawOwnerTape.Job :=
  ⟨z.val.1.q,z.val.1.c,z.val.1.fit,⟨z.val.2.val,z.property⟩⟩
def ownerAt (z : FiberMatchTape.Inside h) :=
  (CNFCloning.owner (reader z).q.cnf (Inverse.target (reader z).original)).val

abbrev probe := indexed raw (fun a=>h a+1)

theorem owner_file : Num (fun z : FiberMatchTape.Inside h=>probe z.val) ownerAt := by
  let s := fun z : FiberMatchTape.Inside h=>probe z.val
  have query : Prints s (RawOwnerTape.Job.onWire ∘ reader) :=
    (copy s).first.first.both (copy s).second
  exact query.then_ (RawOwnerTape.certified_owner.reindex reader)

/-- Measure certificate record count directly by emitting one tally token
per literal separator; no user-supplied number of candidates is used. -/
theorem count_file : Num raw h := by
  let marker := fun b : Bool=> if b then ([] : Word) else [true]
  have stitch := (copy raw).first.second.then_ (substitute (fun z : Job=>CertificateBytes.numbers z.c) marker)
  apply stitch.congr
  intro z
  change (CertificateBytes.numbers z.c).flatMap marker=tally z.c.length
  induction z.c with
  | nil => rfl
  | cons q qs ih =>
    change ((List.replicate q true++[false])++CertificateBytes.numbers qs).flatMap marker=tally (qs.length+1)
    rw [List.flatMap_append,List.flatMap_append,ih]
    simp [marker,List.flatMap_replicate,tally,List.replicate_succ]

/-- This one actual ordinary program reads the entire specified search
window, checks real CNF ownership, and emits the first matching ordinal
or the final sentinel. Exactly the supplied certificate order is used. -/
theorem first_match : Num raw (fun a=>(FiberSuccessorTape.first (fun a=>h a+1)
    (FiberMatchTape.mask h (fun a=>a.wanted.val) Job.lower ownerAt)
    (FiberMatchTape.live h (fun a=>a.wanted.val) Job.lower ownerAt) a).val) :=
  FiberMatchTape.find_first raw h count_file (fun a=>a.wanted.val) Job.lower ownerAt
    (copy raw).second.first (copy raw).second.second owner_file

#print axioms count_file
#print axioms owner_file
#print axioms first_match
end Paper7.DiagonalFrontend.CertifiedFiberTape

