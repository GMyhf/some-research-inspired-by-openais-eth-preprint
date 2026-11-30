import Paper7.WordMemoryPublicProcessorSweep

/-! The first two operations of an ordinary clock really compute all
request pins from the live registers and clear the scratch read word.
The memory before this slot stays available for the chronological scan. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

theorem start_next (c : Processor s b B) (j : ℕ):start c (j+1)=start c j+stride c:=Nat.succ_mul ..
theorem earlier (c : Processor s b B) {i j : ℕ} (h:i<j):start c i+stride c ≤ start c j:=by
  rw [←start_next];exact start_mono c h
theorem wide (c : Processor s b B):s+pinWidth b B+B ≤ stride c:=by
  unfold stride postedOffset stageOffset;omega

def ready (c : Processor s b B) (t tmp : Term k):Family k:=
  .seq (rawIssue c (startTerm c t) tmp) (NativeBinary.zeroTemplate (.constant B) (accumulator c t))

theorem cleared (w a : ℕ) (m : ℤ → Bool):
    wordAt (rows 0 m (NativeBinary.zeroRows w a)) a=bits (0:BitVec w):=by
  have h:=NativeBinary.zero_value w a m
  rw [NativeBinary.low_zero] at h
  have rep:List.replicate w false=List.ofFn (fun i:Fin w=>bits (0:BitVec w) i):=by
    have eq:(fun i:Fin w=>bits (0:BitVec w) i)=(fun _=>false):=funext (fun i=>Nat.zero_testBit i.val)
    rw [eq,List.ofFn_const]
  rw [rep] at h
  exact funext (NativeBinary.view_field _ a w _ h)

theorem ready_value (c : Processor s b B) (t tmp : Term k) (v : Fin k → ℕ)
    (m : ℤ → Bool) (space:start c (t.eval v)+s+pinWidth b B+B ≤ tmp.eval v):
    let l:=start c (t.eval v)
    let A:=l+s+pinWidth b B
    let out:=rows 0 m ((ready c t tmp).rows v)
    requestAt out (l+s)=c.issue.run (wordAt m l) ∧ wordAt out A=bits (0:BitVec B) ∧
      ∀i:ℕ,i<l+s → out i=m i:=by
  let l:=start c (t.eval v)
  let A:=l+s+pinWidth b B
  let F:=rawIssue c (startTerm c t) tmp
  let first_:=rows 0 m (F.rows v)
  have bval:(startTerm c t).eval v=l:=starts ..
  have aval:(accumulator c t).eval v=A:=by change (startTerm c t).eval v+(s+pinWidth b B)=_;rw [bval];exact (Nat.add_assoc ..).symm
  obtain ⟨issued,old⟩:=written_raw c (startTerm c t) tmp v (by rw [bval];omega) m
  rw [bval] at issued old
  change _ ∧ _ ∧ _
  have joined_:(ready c t tmp).rows v=F.rows v++NativeBinary.zeroRows B A:=by rw [ready,Family.rows,NativeBinary.zero_template,aval];rfl
  rw [joined_,rows_append]
  refine ⟨?_,cleared B A first_,?_⟩
  · funext p
    exact (NativeBinary.map_outside B _ _ A _ first_ _ (Or.inl (by have:=(pinNo p).isLt;omega))).trans (issued p)
  · intro i h
    exact (NativeBinary.map_outside B _ _ A _ first_ i (Or.inl (by omega))).trans (old i h)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.ready_value
