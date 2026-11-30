import Paper7.NormalBarrierSparseWalshCITapeFiniteDriver
import Paper7.NormalBarrierSparseWalshCITapeRecordTrace

/-! A sequential finite-state filter consumes one ordinary source
cell at every event and can emit one output bit at that event. A
single additional event processes the first blank. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.FinitePass
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Spec (S:Type) where
  entry_:S
  code:S→Word
  blank:code entry_=[]
  step:S→Bool→S×Option Bool
  close:S→Option Bool
def driver (p:Spec S):Duplex.Program S:=⟨p.entry_,p.code,p.blank,fun s l b=>
  if l then ⟨(p.step s b).2,true,false,(p.step s b).1⟩ else ⟨p.close s,false,true,s⟩⟩
def scan (p:Spec S) (s:S):Word→S×Word
  | []=>(s,[])
  | b::bs=>let q:=p.step s b;let r:=scan p q.1 bs;(r.1,q.2.toList++r.2)
def result (p:Spec S) (x:Word):=let q:=scan p p.entry_ x;q.2++(p.close q.1).toList

theorem append (p:Spec S) (s:S) (x y:Word):scan p s (x++y)=
    let u:=scan p s x;let v:=scan p u.1 y;(v.1,u.2++v.2) := by
  induction x generalizing s with | nil=>rfl | cons b bs ih=>simp only [List.cons_append,scan,ih,List.append_assoc]

def Aligned (c:Duplex.Cursor S) (s:S) (i:ℤ) (out:Word):Prop:=c.state=s ∧ c.pos=i ∧ c.out=out ∧ c.done_=false
theorem scanning (p:Spec S) (L:ℕ) (fits:∀s,(p.code s).length≤L) (s:S) (pre xs y:Word) (c:Duplex.Cursor S)
    (al:Aligned c s pre.length y):
    let x:=pre++xs
    let q:=scan p s xs
    ∃z,Duplex.Path (driver p) x L c z xs.length ∧ Aligned z q.1 x.length (y++q.2) := by
  induction xs generalizing s pre y c with
  | nil=>exact ⟨c,.nil _,by simpa [scan] using al⟩
  | cons b bs ih=>
    let x:=pre++b::bs
    let front:=pre++[b]
    let q:=p.step s b
    obtain ⟨st,pos,out,live⟩:=al
    let v:=Duplex.next (driver p) x c
    have one:Duplex.Path (driver p) x L c v 1:=Duplex.Path.single _ _ _ _ live (fits _)
    have raw:=Scratch.Map.raw_here pre bs b
    have bit:Duplex.media x c.pos 0=b:=by rw [pos];exact raw.1
    have mark:Duplex.media x c.pos 1=true:=by rw [pos];exact raw.2
    have step_:(driver p).tick c.state (Duplex.media x c.pos 1) (Duplex.media x c.pos 0)=⟨q.2,true,false,q.1⟩:=by rw [mark,bit,st];rfl
    have to_:Aligned v q.1 front.length (y++q.2.toList):=by
      dsimp only [v,Aligned,Duplex.next];rw [step_];cases h:q.2 <;>simp [Duplex.advance,Duplex.sent,pos,out,front]
    have eq_:front++bs=x:=by simp [front,x,List.append_assoc]
    obtain ⟨z,more,last⟩:=ih q.1 front (y++q.2.toList) v to_
    rw [eq_] at more last
    refine ⟨z,(show 1+bs.length=(b::bs).length by simp [Nat.add_comm]) ▸ one.chain more,?_⟩
    simpa only [scan,q,List.append_assoc] using last

theorem physical {S:Type} [Finite S] (p:Spec S) (uniq:Function.Injective p.code):
    ∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,∃t≤(x.length+1)*A,
      FileCall.Returns D o (Fields.word x) (Fields.word (result p x)) t t := by
  classical
  letI:=Fintype.ofFinite S
  let L:ℕ:=Finset.univ.sup (fun s=>(p.code s).length)
  have size (s:S):(p.code s).length≤L:=Finset.le_sup (f:=fun s:S=>(p.code s).length) (Finset.mem_univ s)
  obtain ⟨D,o,A,e,go⟩:=Duplex.physical (driver p) (FiniteDriver.realized _ uniq)
  refine ⟨D,o,A*(L+1)^e+25,?_⟩;intro x
  let c:=Duplex.start (driver p)
  let q:=scan p p.entry_ x
  obtain ⟨z,path,st,pos,out,live⟩:=scanning p L size p.entry_ [] x [] c ⟨rfl,rfl,rfl,rfl⟩
  simp only [List.nil_append] at path pos out
  let end_:=Duplex.next (driver p) x z
  have final_:Duplex.Path (driver p) x L z end_ 1:=Duplex.Path.single _ _ _ _ live (size _)
  have blank:Duplex.media x z.pos 1=false:=by rw [pos];exact Relativized.Counter.after_cell (Fields.word x)
  have eff:(driver p).tick z.state (Duplex.media x z.pos 1) (Duplex.media x z.pos 0)=⟨p.close q.1,false,true,q.1⟩:=by rw [blank,st];rfl
  have halted:end_.done_=true:=by dsimp only [end_,Duplex.next];rw [eff]
  have answer:end_.out=result p x:=by
    dsimp only [end_,Duplex.next];rw [eff,out];cases h:p.close q.1 <;>simp [result,q,Duplex.sent] at h ⊢ <;>simp [h]
  obtain ⟨t,bound,run⟩:=go x (x.length+1) L end_ (path.chain final_) halted (size _)
  rw [answer] at run
  refine ⟨t,bound.trans ?_,run⟩
  have calc_ (n a:ℕ):22+(n+1)*a+(n+1)+2≤(n+1)*(a+25):=by rw [Nat.mul_add];omega
  exact calc_ _ _

end Paper7.NormalBarrier.SparseWalshCI.FinitePass
#print axioms Paper7.NormalBarrier.SparseWalshCI.FinitePass.physical

