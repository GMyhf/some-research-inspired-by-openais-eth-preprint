import Paper7.WordMemoryPublicProcessorAnswered
import Paper7.WordMemoryPublicProcessorStageMemory

/-! The complete original record in one clock slot carries the real query,
response, posted pins and every original stage gate. Reading it later needs
only the fixed offsets of this slot and its public clock index. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic GateClauses MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter

def actual (c : Processor s b B) (x : State s) (j : ℕ):=frame c (x,fun _=>0) j
def stageArgs (c : Processor s b B) (x : State s) (j : ℕ):=
  stageInput (actual c x j).1 (answer c (actual c x j))
def postedPins (c : Processor s b B) (x : State s) (j : ℕ) (p : SourcePin b B):=
  (stage c).run (stageArgs c x j) (.inr (.inl p))

structure Present (c : Processor s b B) (x : State s) (j : ℕ) (m : ℤ → Bool):Prop where
  issued : requestAt m (start c j+s)=c.issue.run (actual c x j).1
  reply : wordAt m (start c j+s+pinWidth b B)=bits (answer c (actual c x j))
  posted : requestAt m (start c j+postedOffset c)=postedPins c x j
  gate (a : Aux (stage c)):m (start c j+stageOffset s b B+(numbered _ a).val:ℕ)=gateValues (stage c) (stageArgs c x j) a

theorem present_kept (c : Processor s b B) (x : State s) (j : ℕ) (m m' : ℤ → Bool)
    (same:∀i:ℕ,i<start c j+stride c → m' i=m i) (record:Present c x j m):Present c x j m':=by
  have cap:=wide c
  refine ⟨?_,?_,?_,?_⟩
  · funext p;exact (same _ (by have:=(pinNo p).isLt;omega)).trans (congrFun record.issued p)
  · funext i;exact (same _ (by have:=i.isLt;omega)).trans (congrFun record.reply i)
  · funext p;exact (same _ (by unfold stride;have:=(pinNo p).isLt;omega)).trans (congrFun record.posted p)
  · intro a
    exact (same _ (by unfold stride postedOffset;have:=(numbered (stage c) a).isLt;omega)).trans (record.gate a)

theorem advance_rows (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ):
    (advance c t T).rows v=(answered c t T).rows v++(stageRows c (startTerm c t)).rows v:=by
  simp only [advance,answered,ready,Family.rows,List.append_assoc]

theorem advanced (c : Processor s b B) (t T : Term k) (v : Fin k → ℕ) (x : State s) (m : ℤ → Bool)
    (space:start c (t.eval v)+s+pinWidth b B+B ≤ T.eval v)
    (regs:wordAt m (start c (t.eval v))=(actual c x (t.eval v)).1)
    (archive:∀j<t.eval v,Present c x j m):
    let n:=t.eval v
    let out:=rows 0 m ((advance c t T).rows v)
    Present c x n out ∧ wordAt out (start c (n+1))=(actual c x (n+1)).1 ∧
      ∀j<n,Present c x j out:=by
  let n:=t.eval v
  let l:=start c n
  let M:=rows 0 m ((answered c t T).rows v)
  let O:=rows 0 M ((stageRows c (startTerm c t)).rows v)
  obtain ⟨raw,rp,unchanged_⟩:=answers c t T v x m space regs (fun j h=>(archive j h).issued)
  have observed:Sum.elim (wordAt (n:=s) M l) (wordAt (n:=B) M (l+(s+pinWidth b B)))=stageArgs c x n:=by
    have st:wordAt M l=(actual c x n).1:=by
      rw [←regs];funext i;exact unchanged_ _ (by change l+i.val<l+s;have:=i.isLt;omega)
    have response_:wordAt M (l+(s+pinWidth b B))=bits (answer c (actual c x n)):=by
      rw [←Nat.add_assoc];exact rp
    rw [st,response_];rfl
  obtain ⟨gv,pins,st,below⟩:=staged c (startTerm c t) v M
  rw [starts] at gv pins st below
  change ∀i:ℕ,i<l+stageOffset s b B → O i=M i at below
  change ∀p:SourcePin b B,O (l+postedOffset c+(pinNo p).val:ℕ)=
    (stage c).run (Sum.elim (wordAt M l) (wordAt M (l+(s+pinWidth b B)))) (.inr (.inl p)) at pins
  change ∀i:Fin s,O (l+stride c+i.val:ℕ)=
    (stage c).run (Sum.elim (wordAt M l) (wordAt M (l+(s+pinWidth b B)))) (.inl i) at st
  change ∀a:Aux (stage c),O (l+stageOffset s b B+(numbered _ a).val:ℕ)=
    gateValues (stage c) (Sum.elim (wordAt M l) (wordAt M (l+(s+pinWidth b B)))) a at gv
  rw [observed] at gv pins st
  rw [advance_rows,rows_append]
  refine ⟨⟨?_,?_,funext pins,gv⟩,?_,?_⟩
  · funext p;exact (below _ (by change l+s+(pinNo p).val<l+stageOffset s b B;unfold stageOffset;have:=(pinNo p).isLt;omega)).trans (congrFun raw p)
  · funext i;exact (below _ (by change l+s+pinWidth b B+i.val<l+stageOffset s b B;unfold stageOffset;have:=i.isLt;omega)).trans (congrFun rp i)
  · funext i;rw [start_next,actual,frame_next]
    exact (st i).trans (congrFun (stage_spec c (actual c x n).1 (answer c (actual c x n))).1 i)
  · intro j h;apply present_kept c x j m O _ (archive j h)
    have bound:start c j+stride c ≤ l:=earlier c h
    intro i hi
    exact (below i (by omega)).trans (unchanged_ i (by change i<l+s;omega))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.advanced
