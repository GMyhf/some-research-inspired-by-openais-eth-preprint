import Paper7.WordMemoryPublicProcessorRecord

/-! A fixed source loop advances the original finite processor for the
actual unary clock. The history read cost depends only on earlier slots.
Every stage's original-numbered gate, reply and posted pins remain in RAM. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic.PublicAIG.Render (offset)

def buffer (c : Processor s b B) (n : Term k):=offset (startTerm c (offset n 1)) s
def clockBody (c : Processor s b B) (n : Term k):Family (k+1):=advance c index (buffer c n.up)
def processor (c : Processor s b B) (n : Term k):Family k:=.each n (clockBody c n)
def elapsed (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (h : ℕ):=
  (List.range h).flatMap (fun j=>(clockBody c n).rows (extend v j))

theorem initialized (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (h : ℕ)
    (fit:h ≤ n.eval v) (x : State s) (m : ℤ → Bool) (input:wordAt m 0=x):
    let M:=rows 0 m (elapsed c n v h)
    wordAt M (start c h)=(actual c x h).1 ∧ ∀j<h,Present c x j M:=by
  induction h with
  | zero=>exact ⟨by simpa only [start,Nat.zero_mul] using input,fun _ hj=>by omega⟩
  | succ h ih=>
    let z:=extend v h
    let M:=rows 0 m (elapsed c n v h)
    obtain ⟨state,archive⟩:=ih (by omega)
    have idx:(index (k:=k)).eval z=h:=index_value .. 
    have limit:(buffer c n.up).eval z=start c (n.eval v+1)+s:=by
      change (startTerm c (offset n.up 1)).eval (extend v h)+s=_
      rw [starts];congr 2;change n.up.eval (extend v h)+1=_;rw [Term.lifted]
    have room:start c h+s+pinWidth b B+B ≤ start c (n.eval v+1)+s:=by
      have past:=earlier c (show h<n.eval v+1 by omega)
      have space:=wide c
      omega
    have cert:=advanced c (index (k:=k)) (buffer c n.up) z x M
      (by rw [idx,limit];exact room) (idx ▸ state) (idx ▸ archive)
    rw [idx] at cert
    have combine_:rows 0 m (elapsed c n v (h+1))=rows 0 M ((clockBody c n).rows z):=by
      rw [elapsed,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,rows_append];rfl
    rw [combine_]
    refine ⟨cert.2.1,?_⟩
    intro j hj
    by_cases last:j=h
    · subst j;exact cert.1
    · exact cert.2.2 j (by omega)

theorem frame_final (c : Processor s b B) (z : Frame s b B) (n : ℕ):
    (frame c z n).1=(execute c z.1 z.2 n).finalState:=by
  induction n generalizing z with | zero=>rfl | succ n ih=>exact ih (step_ c z)

theorem end_to_end (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (m : ℤ → Bool):
    let N:=n.eval v
    let x:=wordAt (n:=s) m 0
    let M:=rows 0 m ((processor c n).rows v)
    wordAt M (start c N)=(execute c x (fun _=>0) N).finalState ∧
    (∀i:Fin N,wordAt M (start c i.val+s+pinWidth b B)=bits (trueReplies c N x i)) ∧
    ∀j<N,Present c x j M:=by
  let N:=n.eval v
  let x:=wordAt (n:=s) m 0
  obtain ⟨final_,records_⟩:=initialized c n v N le_rfl x m rfl
  have match_:replies c (x,fun _=>0) N=trueReplies c N x:=
    List.ofFn_inj.mp ((replies_exact c (x,fun _=>0) N).trans (true_list c N x).symm)
  exact ⟨final_.trans (frame_final ..),fun i=>(records_ i i.isLt).reply.trans
    (congrArg bits (congrFun match_ i)),records_⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.end_to_end
