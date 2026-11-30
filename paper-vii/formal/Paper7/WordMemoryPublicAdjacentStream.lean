import Paper7.WordMemoryPublicAdjacentExecution

/-! The emitted local gate vectors are followed by the original true
base gate, the suffix conjunctions and the final processor-memory AND.
All of those bits are physically emitted before the output registers. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
open Arithmetic Bitonic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic.PublicAIG.Render (offset)

def checksAnd (b B : ℕ) (k S base tmp : Term p):Source p:=
  combine (loop S (checkSource b B k.up base.up index tmp.up)) (ones (offset S 2) tmp)

theorem checked (b B : ℕ) (k S base tmp : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (dy:S.eval v=slots (k.eval v)) (x : ℕ → Code b B (k.eval v))
    (room:base.eval v+slots (k.eval v)*PackedLog.width b B (k.eval v) ≤ tmp.eval v)
    (stored:Events.Stored (PackedLog.width b B (k.eval v)) (base.eval v) (slots (k.eval v)) m x)
    (ok:(checks none (pins b B (k.eval v) (k.eval v))).run
      (stimulus (k.eval v) (PackedLog.width b B (k.eval v)) x) ()=true):
    let K:=k.eval v
    let A:=result ((checksAnd b B k S base tmp).chunks v) m
    A.2=GateClauses.values (checks none (pins b B K K)) (stimulus K (PackedLog.width b B K) x)++[true] ∧
      ∀i:ℕ,i<tmp.eval v → A.1 i=m i:=by
  let K:=k.eval v
  let N:=slots K
  let L:=loop S (checkSource b B k.up base.up index tmp.up)
  let P:=result (L.chunks v) m
  have source_:L.chunks v=checkPrefix b B k base tmp v N:=by
    change (List.range (S.eval v)).flatMap _=(List.range N).flatMap _
    rw [dy]
  have out:=checks_prefix b B k base tmp v m x room stored N le_rfl
  let R:=result ((ones (offset S 2) tmp).chunks v) P.1
  have joined_ : result ((checksAnd b B k S base tmp).chunks v) m=(R.1,P.2++R.2):=
    joined (L.chunks v) ((ones (offset S 2) tmp).chunks v) m
  rw [joined_]
  have sem:=original_suffix b B K K x ok
  have pre:P.2=(List.range N).flatMap (localAux (wordPins b B K K) (stimulus K (PackedLog.width b B K) x)):=by
    change (result (L.chunks v) m).2=_;rw [source_];exact out.1
  have protect (i : ℕ) (h:i<tmp.eval v):P.1 i=m i:=by change (result (L.chunks v) m).1 i=_;rw [source_];exact out.2 i h
  obtain ⟨truth,stable⟩:=printed_ones (offset S 2) tmp v P.1
  refine ⟨?_,fun i h=>(stable i h.ne).trans (protect i h)⟩
  change P.2++(result ((ones (offset S 2) tmp).chunks v) P.1).2=_
  rw [pre,truth,sem,List.append_assoc,←List.replicate_succ']
  change _++List.replicate (S.eval v+2) true=_;rw [dy]

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.checked
