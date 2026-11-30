import Paper7.WordMemoryPublicPackingOriginal
import Paper7.WordMemoryPublicOutputRanges
import Paper7.WordMemoryPublicSortAuxiliary

/-! The stored, row-major packed words are exactly the original input
gates' auxiliary bits. The output source emits this complete contiguous
interval, including leading, padding and internal zero bits. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic Bitonic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter

theorem packed_stream (b B d q : ℕ) (base : ℕ) (m : ℤ → Bool) (f : Fin q × SourcePin b B → Bool)
    (stored:Events.Stored (PackedLog.width b B d) base (slots d) m (sourceRows d (actions f))):
    List.ofFn (ProcessorTrace.wordAt (n:=slots d*PackedLog.width b B d) m base)=
      GateClauses.values (inputBlock b B q d) f:=by
  let W:=PackedLog.width b B d
  rw [List.ofFn_mul,packed_aux]
  congr 1;congr 1;funext r;congr 1;funext j
  have eq:=stored r r.isLt j
  change m (base+(r.val*W+j.val):ℕ)=_
  simpa only [slot,Nat.add_assoc] using eq

theorem echo_packed (c : Processor s b B) (n S k : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (dy:S.eval v=slots (k.eval v)) (f : Fin (n.eval v) × SourcePin b B → Bool)
    (stored:Events.Stored (PackedLog.width b B (k.eval v)) ((bankTerm c n).eval v) (S.eval v) m
      (sourceRows (k.eval v) (actions f))):
    result ((echo (bankTerm c n) (S.times (widthTerm b B k))).chunks v) m=
      (m,GateClauses.values (inputBlock b B (n.eval v) (k.eval v)) f):=by
  rw [echo_read,Term.times_value,width_value,dy]
  rw [dy] at stored
  exact congrArg (Prod.mk m) (packed_stream b B _ _ _ m f stored)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.echo_packed
