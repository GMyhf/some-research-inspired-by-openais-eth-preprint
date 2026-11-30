import FiberSuccessorTape
import Paper7.NativePhysicalSlotRanks

noncomputable section
namespace Paper7.DiagonalFrontend.CertificateCurrentTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform Numbers

structure Job where
  body : List Nat
  simple : body.Nodup
  current : Fin body.length

def N (a : Job) : Nat := a.body.length
def payload (a : Job) : Word := CertificateBytes.numbers a.body
def src (a : Job) : Word := pair (payload a) (tally a.body[a.current])
def query (z : At N) : CertificateTapeLookup.Record := ⟨z.1.body,z.2⟩

def test (a : Job) (i : Fin (N a)) : Bool := decide (a.body[i]=a.body[a.current])

theorem number_file : Num src N := by
  let bit := fun b : Bool=>if b then ([] : Word) else [true]
  apply ((copy src).first.then_ (substitute payload bit)).congr
  intro a
  unfold payload N
  induction a.body with
  | nil => rfl
  | cons v vs ih =>
    change ((List.replicate v true++[false])++CertificateBytes.numbers vs).flatMap bit=tally (vs.length+1)
    rw [List.flatMap_append,List.flatMap_append,ih]
    simp [bit,List.flatMap_replicate,tally,List.replicate_succ]

theorem eligible : Flag (indexed src N) (fun z=>test z.1 z.2) := by
  let s := indexed src N
  have packed : Prints s (CertificateTapeLookup.recordSrc ∘ query) :=
    (copy s).first.first.both (copy s).second
  have read := packed.then_ (CertificateTapeLookup.record_value.reindex query)
  exact Capped.totalize (equals read.computes (copy s).first.second.computes)

theorem live (a : Job) : 0<(NativePhysicalSlots.slots (test a)).length := by
  apply List.length_pos_of_mem (a:=a.current)
  apply (NativePhysicalSlots.member _ _).mpr
  simp [test]
  rfl

theorem exact_index (a : Job) :
    FiberSuccessorTape.first N test live a = a.current := by
  let j : Fin (NativePhysicalSlots.slots (test a)).length := ⟨0,live a⟩
  have h := NativePhysicalSlots.occupied (test a) j
  have e : a.body[(NativePhysicalSlots.physical (test a) j)]=a.body[a.current] := of_decide_eq_true h
  exact (List.nodup_iff_injective_get.mp a.simple) e

/-- Find the exact current clone record by serial ID, not by a position
supplied on a work tape. The caller can then add one for the lower bound. -/
theorem lower_file : Num src (fun a=>a.current.val+1) := by
  apply (FiberSuccessorTape.first_file src N test number_file eligible live).successor.congr
  intro a
  rw [exact_index]

#print axioms exact_index
#print axioms lower_file
end Paper7.DiagonalFrontend.CertificateCurrentTape


