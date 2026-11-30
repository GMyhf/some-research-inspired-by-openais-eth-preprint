import Paper7.WordMemoryPublicProcessorIssue

/-! Each physical clock starts from the actual register state. It computes
the current request, scans the earlier written finite records, masks the
result, and retains the exact response and the original request together. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

def answered (c : Processor s b B) (t T : Term k):Family k:=
  .seq (ready c t T) (.seq (historyLoop c t T) (finishRead b B (offset (startTerm c t) s) (accumulator c t) T))

theorem answers (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ) (x : State s) (m : ℤ → Bool)
    (space:start c (t.eval v)+s+pinWidth b B+B ≤ T.eval v)
    (regs:wordAt m (start c (t.eval v))=(frame c (x,fun _=>0) (t.eval v)).1)
    (archive:∀j<t.eval v,requestAt m (start c j+s)=c.issue.run (frame c (x,fun _=>0) j).1):
    let l:=start c (t.eval v)
    let z:=frame c (x,fun _=>0) (t.eval v)
    let out:=rows 0 m ((answered c t T).rows v)
    requestAt out (l+s)=c.issue.run z.1 ∧
      wordAt out (l+s+pinWidth b B)=bits (answer c z) ∧ ∀i:ℕ,i<l+s → out i=m i:=by
  let z:Frame s b B:=(x,fun _=>0)
  let n:=t.eval v
  let l:=start c n
  let A:=l+s+pinWidth b B
  let q:=offset (startTerm c t) s
  let a:=accumulator c t
  have qv:q.eval v=l+s:=by change (startTerm c t).eval v+s=_;rw [starts]
  have av:a.eval v=A:=by change (startTerm c t).eval v+(s+pinWidth b B)=_;rw [starts];exact (Nat.add_assoc ..).symm
  let M:=rows 0 m ((ready c t T).rows v)
  let N:=rows 0 M ((historyLoop c t T).rows v)
  obtain ⟨query,zero,keep⟩:=ready_value c t T v m space
  change requestAt M (l+s)=c.issue.run (wordAt m l) at query
  rw [regs] at query
  have stored (j : ℕ) (hj:j<n):requestAt M (start c j+s)=c.issue.run (frame c z j).1:=by
    rw [←archive j hj];funext p
    have hi:=earlier c hj
    have cap:=wide c
    change start c j+stride c ≤ l at hi
    exact keep _ (by change start c j+s+(pinNo p).val<l+s;have:=(pinNo p).isLt;omega)
  have scanned:=swept c t T v z M space stored zero n le_rfl
  rw [←sweep_source] at scanned
  have sameq:requestAt (b:=b) (B:=B) N (l+s)=requestAt M (l+s):=by
    funext p;exact scanned.2 _ (by change l+s+(pinNo p).val<l+s+pinWidth b B;have:=(pinNo p).isLt;omega)
  have acc:wordAt N (a.eval v)=bits ((frame c z n).2 (addressOf (requestAt (b:=b) (B:=B) N (q.eval v)))):=by
    rw [av,qv,sameq];exact scanned.1
  have QA:q.eval v+pinWidth b B ≤ T.eval v:=by rw [qv];change A+B ≤ T.eval v at space;omega
  have AA:a.eval v+B ≤ T.eval v:=by rw [av];exact space
  obtain ⟨reply,old⟩:=read_finish b B q a T v N QA AA (frame c z n).2 acc
  rw [av,qv,sameq,query] at reply
  have exec:rows 0 m ((answered c t T).rows v)=rows 0 N ((finishRead b B q a T).rows v):=by
    rw [answered,Family.rows,rows_append,Family.rows,rows_append]
  rw [exec]
  refine ⟨?_,reply,?_⟩
  · funext p
    have small:l+s+(pinNo p).val<A:=by have:=(pinNo p).isLt;omega
    exact (old _ (by omega) (Or.inl (av ▸ small))).trans (congrFun (sameq.trans query) p)
  · intro i hi
    change i<l+s at hi
    have ha:i<A:=by omega
    exact (old i (by omega) (Or.inl (av ▸ ha))).trans ((scanned.2 i ha).trans (keep i hi))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.answers
