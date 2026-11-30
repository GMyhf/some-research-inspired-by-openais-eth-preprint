import Paper7.NormalBarrierSparseWalshCITapeFiniteDriver
import Paper7.NormalBarrierSparseWalshCITapeRecordTyped

/-! Expand a raw standard binary word into a standard list of
singleton binary records with an empty initial header. Each source
bit takes three finite streaming events, including both separators. -/
namespace Paper7.NormalBarrier.SparseWalshCI.ByteRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

inductive Mode | boot | read | bit (b:Bool) | stop deriving DecidableEq,Fintype
def code:Mode→Word | .boot=>[] | .read=>[false] | .bit false=>[true] | .bit true=>[false,false] | .stop=>[false,true]
def ret (s:Mode) (p:Option Bool) (take done_:Bool):Duplex.Effect Mode:=⟨p,take,done_,s⟩
def event:Mode→Bool→Bool→Duplex.Effect Mode
  | .boot,_,_=>ret .read (some false) false false
  | .read,true,b=>ret (.bit b) (some true) true false
  | .read,false,_=>ret .read none false true
  | .bit b,_,_=>ret .stop (some b) false false
  | .stop,_,_=>ret .read (some false) false false
def p:Duplex.Program Mode:=⟨.boot,code,rfl,event⟩
theorem fit (s:Mode):(code s).length≤2:=by cases s with | bit b=>cases b <;>decide | _=>decide
theorem real:Duplex.Realized p:=FiniteDriver.realized _ (by decide : Function.Injective code)
def Aligned (c:Duplex.Cursor Mode) (s:Mode) (n:ℤ) (y:Word):Prop:=c.state=s ∧ c.pos=n ∧ c.out=y ∧ c.done_=false
theorem one (x:Word) {s b:Mode} {c:Duplex.Cursor Mode} {j:ℤ} {y:Word} (h:Aligned c s j y) (value:Option Bool) (take:Bool)
    (act:event s (Duplex.media x j 1) (Duplex.media x j 0)=ret b value take false):
    ∃u,Duplex.Path p x 2 c u 1 ∧ Aligned u b (j+Duplex.advance take) (y++value.toList) := by
  obtain ⟨st,pos,out,open_⟩:=h
  refine ⟨Duplex.next p x c,Duplex.Path.single _ _ _ _ open_ (fit _),?_⟩
  have eff:p.tick c.state (Duplex.media x c.pos 1) (Duplex.media x c.pos 0)=ret b value take false:=by rw [st,pos];exact act
  dsimp only [Aligned,Duplex.next];rw [eff];cases value <;>simp [ret,Duplex.sent,pos,out]

def row (b:Bool):Word:=[b]
def rows (x:Word):=Scratch.Map.records (x.map row)
theorem loop (pre xs y:Word) (c:Duplex.Cursor Mode) (h:Aligned c .read pre.length y):
    let x:=pre++xs
    ∃z,Duplex.Path p x 2 c z (3*xs.length) ∧ Aligned z .read x.length (y++rows xs) := by
  induction xs generalizing pre y c with
  | nil=>exact ⟨c,by exact .nil _,by simpa [rows,Scratch.Map.records] using h⟩
  | cons b bs ih=>
    let x:=pre++b::bs
    let front:=pre++[b]
    have cell:=Scratch.Map.raw_here pre bs b
    obtain ⟨v,first,r⟩:=one x h (some true) true (b:=.bit b) (by
      rw [show Duplex.media x pre.length 1=true from cell.2,show Duplex.media x pre.length 0=b from cell.1];rfl)
    have before:Aligned v (.bit b) front.length (y++[true]):=by simpa [front,Duplex.advance] using r
    obtain ⟨u,second,mid⟩:=one x before (some b) false (b:=.stop) rfl
    obtain ⟨a,third,after⟩:=one x mid (some false) false (b:=.read) rfl
    have ready:Aligned a .read front.length (y++[true,b,false]):=by simpa [Duplex.advance,List.append_assoc] using after
    obtain ⟨z,back,good⟩:=ih front (y++[true,b,false]) a ready
    have same:front++bs=x:=by simp [front,x,List.append_assoc]
    rw [same] at back good
    refine ⟨z,(show 1+(1+(1+3*bs.length))=3*(b::bs).length by simp;omega) ▸ first.chain (second.chain (third.chain back)),?_⟩
    change Aligned z .read x.length (y++([true,b,false]++rows bs))
    simpa only [List.append_assoc] using good

def file (x:Word):=false::rows x
theorem physical : ∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,
    ∃t≤(x.length+1)*A,FileCall.Returns D o (Fields.word x) (Fields.word (file x)) t t := by
  obtain ⟨D,o,A,e,run_⟩:=Duplex.physical p real
  refine ⟨D,o,3*(A*3^e)+28,?_⟩;intro x
  let c:=Duplex.start p
  obtain ⟨v,first,entry⟩:=one x (c:=c) (s:=.boot) (j:=0) (y:=[]) ⟨rfl,rfl,rfl,rfl⟩ (some false) false (b:=.read) rfl
  obtain ⟨z,rest,st,pos,out,live⟩:=loop [] x [false] v (by simpa [Duplex.advance] using entry)
  simp only [List.nil_append] at rest pos
  let end_:=Duplex.next p x z
  have last:Duplex.Path p x 2 z end_ 1:=Duplex.Path.single _ _ _ _ live (fit _)
  have blank:Duplex.media x z.pos 1=false:=by rw [pos];exact Relativized.Counter.after_cell (Fields.word x)
  have stop:p.tick z.state (Duplex.media x z.pos 1) (Duplex.media x z.pos 0)=ret .read none false true:=by rw [st,blank];rfl
  have term:end_.done_=true:=by dsimp only [end_,Duplex.next];rw [stop];rfl
  have answer:end_.out=file x:=by dsimp only [end_,Duplex.next];rw [stop];exact out
  obtain ⟨t,ct,run⟩:=run_ x _ 2 end_ (first.chain (rest.chain last)) term (fit _)
  rw [answer] at run
  refine ⟨t,ct.trans ?_,run⟩
  have price (n b:ℕ):22+(1+(3*n+1))*b+(1+(3*n+1))+2≤(n+1)*(3*b+28):=by nlinarith
  exact price _ _

end Paper7.NormalBarrier.SparseWalshCI.ByteRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ByteRows.physical

