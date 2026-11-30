import Paper7.WordMemoryPublicWitnessSource
import Paper7.WordMemoryPublicPayloadCopy
import Paper7.WordMemoryPublicSwapValues

/-! The complete callable exchange first emits its original numbered
gate witnesses and then copies both payloads back to the mutable bank. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.Flat GateClauses
open MultiTape.CounterCode.Stmt.Emitter Bitonic Bitonic.PublicAIG.Render

def twoPins (L R : ℕ) (s : Bool×Fin w):Sig:=⟨(if s.1 then R else L)+s.2.val,false⟩
def originalRows (w L R tmp : ℕ):=(lower (originalSwap w) (twoPins L R) tmp).body
def exchangeChunks (w L R tmp : ℕ):List Chunk:=
  [⟨originalRows w L R tmp,span tmp (count w+6*w)⟩,
   ⟨pulls w tmp L false++pulls w tmp R true,[]⟩]

def exchangeSource (w L R tmp : Term k):Source k:=
  combine (make (exchange w L R tmp false false) tmp ((countTerm w).plus ((.constant 6:Term k).times w)))
    (only (.seq (pull w tmp L false) (pull w tmp R true)))

theorem exchange_source (w L R tmp : Term k) (v : Fin k → ℕ):
    (exchangeSource w L R tmp).chunks v=exchangeChunks (w.eval v) (L.eval v) (R.eval v) (tmp.eval v):=by
  have exact_: (exchange w L R tmp false false).rows v=originalRows (w.eval v) (L.eval v) (R.eval v) (tmp.eval v):=
    original_rows _ _ _ _ _ _ _ _ _ _ (fun _=>rfl) (fun _=>rfl)
  simp only [exchangeSource,combine,make,only,Family.rows,pulled,Term.plus,Term.eval,Bin.eval,counted,Term.times_value,
    exact_,exchangeChunks,span,List.range_zero,List.map_nil,List.cons_append,List.nil_append]

theorem span_auxiliary {I O : Type} (c : Block I O) (p : I → Sig) (tmp : ℕ) (fit:∀i,(p i).cell<tmp) (m : ℤ → Bool):
    (Chunk.mk (lower c p tmp).body (span tmp c.gates)).bits m=GateClauses.values c (fun i=>sample m (p i)):=by
  rw [numbered_values];apply List.ext_getElem
  · simp [Chunk.bits,span]
  · intro i h h'
    simp only [Chunk.bits,span,List.getElem_map,List.getElem_range,List.getElem_ofFn,Chunk.memory]
    have hi:i<c.gates:=by simpa using h'
    let a:Aux c:=(numbered c).symm ⟨i,hi⟩
    have eq:((numbered c) a).val=i:=by simp [a]
    have ans:=auxiliary c p tmp fit m a
    rw [eq] at ans;exact ans

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.exchange_source
