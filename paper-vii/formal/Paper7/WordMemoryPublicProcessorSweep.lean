import Paper7.WordMemoryPublicProcessorRead

/-! Induction over the actual earlier slots read by the source loop.
Scanning the real stored requests reconstructs every update of the original
memory at the single queried address. All earlier slots remain intact. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic.PublicAIG.Render (offset)

def sweepRows (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ) (j : ℕ):=
  (scanCell b B (offset (startTerm c t.up) s) (offset (startTerm c index) s)
    (accumulator c t.up) T.up).rows (extend v j)
def sweep (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ) (h : ℕ):=
  (List.range h).flatMap (sweepRows c t T v)
theorem sweep_source (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ):
    (historyLoop c t T).rows v=sweep c t T v (t.eval v):=rfl

theorem start_mono (c : Processor s b B) {i j : ℕ} (h:i ≤ j):start c i ≤ start c j:=
  Nat.mul_le_mul_right _ h

theorem swept (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ) (z : Frame s b B)
    (m : ℤ → Bool) (space:start c (t.eval v)+s+pinWidth b B+B ≤ T.eval v)
    (raw:∀j<t.eval v,requestAt m (start c j+s)=c.issue.run (frame c z j).1)
    (seed:wordAt m (start c (t.eval v)+s+pinWidth b B)=
      bits (z.2 (addressOf (requestAt (b:=b) (B:=B) m (start c (t.eval v)+s)))))
    (h : ℕ) (fit:h ≤ t.eval v):
    let l:=start c (t.eval v)
    let A:=l+s+pinWidth b B
    let out:=rows 0 m (sweep c t T v h)
    wordAt out A=bits ((frame c z h).2 (addressOf (requestAt (b:=b) (B:=B) m (l+s)))) ∧
      ∀i:ℕ,i<A → out i=m i:=by
  let l:=start c (t.eval v)
  let A:=l+s+pinWidth b B
  induction h with
  | zero=>exact ⟨seed,fun _ _=>rfl⟩
  | succ h ih=>
    let prev:=rows 0 m (sweep c t T v h)
    obtain ⟨acc,keep⟩:=ih (by omega)
    let u:=extend v h
    let q:=offset (startTerm c t.up) s
    let r:Term (k+1):=offset (startTerm c index) s
    let a:=accumulator c t.up
    have qv:q.eval u=l+s:=by
      change (startTerm c t.up).eval (extend v h)+s=_
      rw [starts,Term.lifted]
    have rv:r.eval u=start c h+s:=by
      change (startTerm c index).eval (extend v h)+s=_
      rw [starts,index_value]
    have av:a.eval u=A:=by
      change (startTerm c t.up).eval (extend v h)+(s+pinWidth b B)=_
      rw [starts,Term.lifted];exact (Nat.add_assoc ..).symm
    have tv:T.up.eval u=T.eval v:=Term.lifted .. 
    have past:start c h ≤ l:=start_mono c (by omega)
    have rq:requestAt (b:=b) (B:=B) prev (l+s)=requestAt m (l+s):=by
      funext p;exact keep _ (by have:=(pinNo p).isLt;omega)
    have ro:requestAt prev (start c h+s)=c.issue.run (frame c z h).1:=by
      rw [←raw h (by omega)];funext p;exact keep _ (by have:=(pinNo p).isLt;omega)
    have A0:wordAt prev (a.eval u)=bits ((frame c z h).2 (addressOf (requestAt (b:=b) (B:=B) prev (q.eval u)))):=by
      rw [av,qv,rq];exact acc
    have QQ:q.eval u+pinWidth b B ≤ T.up.eval u:=by rw [qv,tv];change l+s+pinWidth b B+B ≤ T.eval v at space;omega
    have RR:r.eval u+pinWidth b B ≤ T.up.eval u:=by rw [rv,tv];change l+s+pinWidth b B+B ≤ T.eval v at space;omega
    have AA:a.eval u+B ≤ T.up.eval u:=by rw [av,tv];exact space
    obtain ⟨new_,old⟩:=read_update b B q r a T.up u prev QQ RR AA (frame c z h).2 A0
    rw [av,rv,qv,rq,ro] at new_
    have join:rows 0 m (sweep c t T v (h+1))=rows 0 prev (sweepRows c t T v h):=by
      rw [sweep,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,rows_append];rfl
    rw [join,frame_next]
    refine ⟨new_,?_⟩
    intro i small
    exact (old i (by rw [tv];change l+s+pinWidth b B+B ≤ T.eval v at space;omega) (Or.inl (av ▸ small))).trans (keep i small)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.swept
