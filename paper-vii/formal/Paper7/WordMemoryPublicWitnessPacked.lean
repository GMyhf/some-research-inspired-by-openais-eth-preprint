import Paper7.WordMemoryPublicOriginalCircuit
import Paper7.WordMemoryPublicPackingStream
import Paper7.WordMemoryPublicSortBank

/-! The measured continuation receives the actual clock, padding size and
depth. It computes the original packed verifier input from the same live
processor bank and emits its original complete gate interval. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
open Arithmetic Bitonic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter
open ProcessorTrace (Present wordAt)

def clock:Term 3:=.var 0
def capacity:Term 3:=.var 1
def layers:Term 3:=.var 2
def geometry (n : ℕ):Fin 3 → ℕ:=![n,slots (depth n),depth n]
def wordWidth (b B : ℕ):=Packing.widthTerm b B layers
def bank (c : Processor s b B):=Packing.bankTerm c clock
def scratch (c : Processor s b B):=(bank c).plus (capacity.times (wordWidth b B))
def wordStart (c : Processor s b B) (n : ℕ):=(bank c).eval (geometry n)
def cutoff (c : Processor s b B) (n : ℕ):=(ProcessorTrace.buffer c clock).eval (geometry n)
theorem limit (c : Processor s b B) (n : ℕ):cutoff c n=ProcessorTrace.start c (n+1)+s:=Packing.buffer_value ..
theorem space (c : Processor s b B) (n : ℕ):
    (scratch c).eval (geometry n)=wordStart c n+slots (depth n)*wordW b B n:=by
  change _+(capacity.times (wordWidth b B)).eval (geometry n)=_
  rw [Term.times_value];rfl
theorem cut_inside (c : Processor s b B) (n : ℕ):cutoff c n ≤ wordStart c n:=
  Nat.le_add_right (cutoff c n) (ProcessorTrace.pinWidth b B)

def packed (c : Processor s b B):Source 3:=
  combine (Packing.prepare c clock capacity layers)
    (echo (bank c) (capacity.times (wordWidth b B)))

theorem packed_done (c : Processor s b B) (n : ℕ) (x : State s) (m : ℤ → Bool)
    (records:∀j<n,Present c x j m):
    let d:=depth n
    let R:=result ((packed c).chunks (geometry n)) m
    R.2=GateClauses.values (inputBlock b B n d) (originalPins c x n) ∧
    Events.Stored (wordW b B n) (wordStart c n) (slots d) R.1 (wordInput c x n) ∧
    ∀i:ℕ,i<cutoff c n → R.1 i=m i:=by
  let v:=geometry n
  let P:=result ((Packing.prepare c clock capacity layers).chunks v) m
  obtain ⟨empty,stored,old⟩:=Packing.original_bank c clock capacity layers v rfl x m records
  have output:=Packing.echo_packed c clock capacity layers v P.1 rfl (originalPins c x n) stored
  change result ((echo (bank c) (capacity.times (wordWidth b B))).chunks v) P.1=
    (P.1,GateClauses.values (inputBlock b B n (depth n)) (originalPins c x n)) at output
  have finished:result ((packed c).chunks v) m=(P.1,GateClauses.values (inputBlock b B n (depth n)) (originalPins c x n)):=by
    change result ((Packing.prepare c clock capacity layers).chunks v++(echo (bank c) (capacity.times (wordWidth b B))).chunks v) m=_
    rw [joined]
    change (let R:=result ((echo (bank c) (capacity.times (wordWidth b B))).chunks v) P.1
            (R.1,P.2++R.2))=_
    rw [output,show P.2=[] from empty];rfl
  rw [finished];exact ⟨rfl,stored,old⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness.packed_done
