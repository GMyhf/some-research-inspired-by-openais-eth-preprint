import Paper7.WordMemoryPublicExchangeSource
import Paper7.WordMemoryPublicReverseBank

/-! Generate every exchange and reversal record by traversing the actual
dyadic network from the bare clock. Whole-word copies and the running
witness stream use distinct physical tapes. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public Bitonic
open Bitonic.PublicTrace (Event)
namespace Events
def slotTerm (a w i : Term k):=a.plus (i.times w)
theorem slot_value (a w i : Term k) (v : Fin k → ℕ):(slotTerm a w i).eval v=slot (a.eval v) (w.eval v) (i.eval v):=by
  simp only [slotTerm,slot,Term.plus,Term.eval,Bin.eval,Term.times_value]

def reverseSource (w h L T : Term k):Source k:=
  combine (loop h (only (NativeBinary.copyTemplate w.up
    (slotTerm L.up w.up ((h.up.minus (.constant 1)).minus index)) (slotTerm T.up w.up index))))
    (only (NativeBinary.copyTemplate (h.times w) T L))

theorem reverse_source (w h L T : Term k) (v : Fin k → ℕ):
    (reverseSource w h L T).chunks v=reverseChunks (w.eval v) (h.eval v) (L.eval v) (T.eval v):=by
  simp only [reverseSource,combine,loop,only,make,NativeBinary.copy_template,slot_value,Term.times_value,
    Term.minus,Term.eval,Bin.eval,Term.lifted,index_value,span,List.range_zero,List.map_nil,reverseChunks,savedChunks,savedRows]
  congr 1;exact List.flatMap_pure_eq_map ..

def number (params : Fin 3 → ℕ):Event → List Chunk
  | .exchange a b=>exchangeChunks (params 0) (slot (params 1) (params 0) a) (slot (params 1) (params 0) b) (params 2)
  | .reverse a h=>reverseChunks (params 0) h (slot (params 1) (params 0) a) (params 2)
def eventWriter:PublicTrace.Parameters.Writer 3 RecordSource.Sym where
  exchange:=fun q a b=>(exchangeSource (q 0) (slotTerm (q 1) (q 0) a) (slotTerm (q 1) (q 0) b) (q 2)).printer
  reverse:=fun q a h=>(reverseSource (q 0) h (slotTerm (q 1) (q 0) a) (q 2)).printer

theorem event_written:PublicTrace.Parameters.Meaning eventWriter (fun q e=>RecordSource.file (records (number q e))):=by
  constructor
  · intro k q a b v
    rw [eventWriter,Source.exact_,exchange_source,slot_value,slot_value];rfl
  · intro k q a h v
    rw [eventWriter,Source.exact_,reverse_source,slot_value];rfl

def args (w base tmp : Term k):PublicTrace.Parameters.Args 3 k:=![w,base,tmp]

def sortSource (clock : Term k) (w base tmp : Term (k+2)):Source k where
  printer:=PublicTrace.dimensions clock (PublicTrace.Parameters.sortWriter eventWriter (args w base tmp)
    (.constant 0) (index (k:=k)).up)
  chunks:=fun v=>
    let d:=depth (clock.eval v)
    let q:=PublicTrace.Parameters.params (args w base tmp) (extend (extend v (slots d)) d)
    (PublicTrace.trace (sort d) 0).flatMap (number q)
  exact_:=by
    intro v
    let d:=depth (clock.eval v)
    rw [PublicTrace.measured_dimensions,PublicTrace.Parameters.sort_written event_written _ _ _ _
      ((Term.lifted _ _ _).trans (index_value _ (slots d)))]
    simp only [Term.eval,records,RecordSource.file,List.flatMap_assoc]
    rfl

end Events
end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events.event_written
