import Paper7.WordMemoryPublicWitnessSource
import Paper7.WordMemoryPublicStaticBlock
import Paper7.WordMemoryPublicProcessorRead

/-! Numeric output ranges are physically printed in increasing cell order.
A register read emits exactly one stream position per addressed bit,
including zeros. Repeated Boolean constants are real fetched cells. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public

theorem range_words (n : ℕ) (f : ℕ → α):
    (List.range n).map f=List.ofFn (fun i:Fin n=>f i.val):=by
  apply List.ext_getElem
  · simp
  · intro i hi hj;simp

theorem echo_read (b n : Term k) (v : Fin k → ℕ) (m : ℤ → Bool):
    result ((echo b n).chunks v) m=(m,List.ofFn (ProcessorTrace.wordAt (n:=n.eval v) m (b.eval v))):=by
  change (m,(span (b.eval v) (n.eval v)).map (fun i:ℕ=>m i)++[])=_
  rw [List.append_nil,span,List.map_map,range_words];rfl

theorem it_reads (xs : List α) (f : α → List Chunk) (m : ℤ → Bool) (g : α → List Bool)
    (val:∀j∈xs,result (f j) m=(m,g j)):
    result (xs.flatMap f) m=(m,xs.flatMap g):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.flatMap_cons,joined,val x List.mem_cons_self]
    dsimp only
    rw [ih (fun j h=>val j (List.mem_cons_of_mem _ h))];rfl

theorem loop_reads (n : Term k) (P : Source (k+1)) (v : Fin k → ℕ) (m : ℤ → Bool)
    (g : ℕ → List Bool) (val:∀i<n.eval v,result (P.chunks (extend v i)) m=(m,g i)):
    result ((loop n P).chunks v) m=(m,(List.range (n.eval v)).flatMap g):=
  it_reads _ _ _ _ (fun i h=>val i (List.mem_range.mp h))

theorem range_lists (n : ℕ) (f : ℕ → List α):
    (List.range n).flatMap f=(List.ofFn (fun i:Fin n=>f i.val)).flatten:=by rw [List.flatMap_def,range_words]

def ones (n cell : Term k):Source k:=
  combine (only (Static.constant cell true)) (loop n (echo cell.up (.constant 1)))

theorem printed_ones (n cell : Term k) (v : Fin k → ℕ) (m : ℤ → Bool):
    let S:=result ((ones n cell).chunks v) m
    S.2=List.replicate (n.eval v) true ∧ ∀i:ℕ,i≠cell.eval v → S.1 i=m i:=by
  let d:=cell.eval v
  let M:=writeRow 0 m (constantRow d true)
  have bit:M d=true:=(last_write m (constantRow d true)).trans (read_constant ..)
  have first_:result ((only (Static.constant cell true)).chunks v) m=(M,[]):=rfl
  have each_ (i : ℕ) (_:i<n.eval v):result ((echo cell.up (.constant 1)).chunks (extend v i)) M=(M,[true]):=by
    rw [echo_read]
    change (M,[M (cell.up.eval (extend v i)+0:ℕ)])=_
    rw [Term.lifted,Nat.add_zero,bit]
  change _ ∧ _
  rw [ones,combine,joined,first_]
  dsimp only
  rw [loop_reads n _ v M (fun _=>[true]) each_]
  refine ⟨?_,fun i h=>other_write _ _ _ h⟩
  change (List.range (n.eval v)).flatMap (fun _=>[true])=_
  rw [←List.map_eq_flatMap];simp

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.printed_ones
