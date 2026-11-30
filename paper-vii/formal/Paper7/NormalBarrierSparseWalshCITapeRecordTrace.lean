import Paper7.NormalBarrierSparseWalshCITapeRecordProgram

/-! Single-event invariants for the row fold and complete emission of
a pending short word. Input and output positions survive all calls. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RecordScan
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
abbrev Pos:=Duplex.Cursor (Option Buffer)
def Aligned (v:Pos) (m:Buffer) (i:ℤ) (y:Word):Prop:=v.state=some m ∧ v.pos=i ∧ v.out=y ∧ v.done_=false
def Bounded (m:Buffer) (M:ℕ):Prop:=m.state.length≤M ∧ m.row.length≤M ∧ m.pending.length≤M
def room (M:ℕ):=5*M+6
theorem fits {m:Buffer} {M:ℕ} (h:Bounded m M):(bytes m).length≤room M:=by rw [bytes_length];dsimp only [room];obtain ⟨_,_,_⟩:=h;omega

theorem byte (f:Ops) (x:Word) (M:ℕ) {c:Pos} {m:Buffer} {i:ℤ} {y:Word} (al:Aligned c m i y)
    (small:Bounded m M) (n:Buffer) (take:Bool) (b:Option Bool)
    (op:event f m (Duplex.media x i 1) (Duplex.media x i 0)=ret n take false b):
    ∃z,Duplex.Path (driver f) x (room M) c z 1 ∧ Aligned z n (i+Duplex.advance take) (y++b.toList) := by
  obtain ⟨mem,pos,out,live⟩:=al
  refine ⟨Duplex.next (driver f) x c,Duplex.Path.single _ _ _ c live (by rw [mem];exact fits small),?_⟩
  have tick:(driver f).tick c.state (Duplex.media x c.pos 1) (Duplex.media x c.pos 0)=ret n take false b:=by rw [mem,pos];exact op
  dsimp only [Aligned,Duplex.next]
  rw [tick]
  cases b <;>simp [ret,Duplex.sent,pos,out]

theorem drain (f:Ops) (x:Word) (M:ℕ) (m:Buffer) (q:Word) (i:ℤ) (y:Word) (c:Pos)
    (al:Aligned c {m with pending:=q} i y) (small:Bounded {m with pending:=q} M):
    ∃z,Duplex.Path (driver f) x (room M) c z q.length ∧ Aligned z {m with pending:=[]} i (y++q) := by
  induction q generalizing c y with
  | nil=>exact ⟨c,.nil _,by simpa using al⟩
  | cons b q ih=>
    have read_:event f {m with pending:=b::q} (Duplex.media x i 1) (Duplex.media x i 0)=
        ret {m with pending:=q} false false (some b):=rfl
    obtain ⟨u,one,at_⟩:=byte f x M al small _ false (some b) read_
    have state:Aligned u {m with pending:=q} i (y++[b]):=by simpa only [Duplex.advance,Bool.false_eq_true,if_false,add_zero] using at_
    have rest:Bounded {m with pending:=q} M:=⟨small.1,small.2.1,(Nat.le_succ q.length).trans small.2.2⟩
    obtain ⟨z,tail,done_⟩:=ih (y++[b]) u state rest
    exact ⟨z,(show 1+q.length=(b::q).length by simp [Nat.add_comm]) ▸ one.chain tail,by simpa [List.append_assoc] using done_⟩

def readState (seed:Bool) (s row:Word):Buffer:=⟨seed,false,false,s,row,[]⟩
theorem input_bits (f:Ops) (M:ℕ) (seed:Bool) (s data_ pre acc after y:Word) (c:Pos)
    (al:Aligned c (readState seed s acc) pre.length y) (sc:s.length≤M) (rowBound:acc.length+data_.length≤M):
    let x:=pre++(Scratch.Map.pairs data_++after)
    ∃z,Duplex.Path (driver f) x (room M) c z (2*data_.length) ∧
      Aligned z (readState seed s (acc++data_)) (pre.length+2*data_.length:ℕ) y := by
  induction data_ generalizing pre acc c with
  | nil=>exact ⟨c,.nil _,by simpa using al⟩
  | cons b data_ ih=>
    let tail:=Scratch.Map.pairs data_++after
    let x:=pre++true::b::tail
    let h:=readState seed s acc
    let g:Buffer:={h with half:=true}
    have bound:Bounded h M:=⟨sc,by change acc.length≤M;omega,by simp [h,readState]⟩
    have one:=Scratch.Map.raw_here pre (b::tail) true
    have marker:event f h (Duplex.media x pre.length 1) (Duplex.media x pre.length 0)=ret g true false:=by
      change event f h (Duplex.media x pre.length 1) (Duplex.media x pre.length 0)=_
      rw [show Duplex.media x pre.length 1=true from one.2,show Duplex.media x pre.length 0=true from one.1];rfl
    obtain ⟨v,first,seen⟩:=byte f x M al bound g true none marker
    let at₁:=pre++[true]
    have pos₁:(pre.length:ℤ)+Duplex.advance true=at₁.length:=by simp [at₁,Duplex.advance]
    have gathered:Aligned v g at₁.length y:=by simpa only [pos₁,Option.toList_none,List.append_nil] using seen
    have eq_:(at₁++b::tail)=x:=by simp [x,at₁,List.append_assoc]
    have yes:=Scratch.Map.raw_here at₁ tail b;rw [eq_] at yes
    let new:=readState seed s (acc++[b])
    have item:event f g (Duplex.media x at₁.length 1) (Duplex.media x at₁.length 0)=ret new true false:=by
      rw [show Duplex.media x at₁.length 1=true from yes.2,show Duplex.media x at₁.length 0=b from yes.1];rfl
    obtain ⟨u,second,saved⟩:=byte f x M gathered (show Bounded g M from bound) new true none item
    let front:=at₁++[b]
    have pos₂:(at₁.length:ℤ)+Duplex.advance true=front.length:=by simp [front,Duplex.advance]
    have next_:Aligned u new front.length y:=by simpa only [pos₂,Option.toList_none,List.append_nil] using saved
    obtain ⟨z,last,done_⟩:=ih front (acc++[b]) u next_ (by simpa [Nat.add_assoc,Nat.add_comm 1] using rowBound)
    have src:front++(Scratch.Map.pairs data_++after)=x:=by simp [x,tail,front,at₁,List.append_assoc]
    rw [src] at last
    change ∃z,Duplex.Path (driver f) x (room M) c z (2*(data_.length+1)) ∧ _
    refine ⟨z,(show 1+(1+2*data_.length)=2*(data_.length+1) by omega) ▸ first.chain (second.chain last),?_⟩
    have pos:front.length+2*data_.length=pre.length+2*(data_.length+1):=by simp [front,at₁];omega
    rw [pos] at done_
    simpa only [List.length_cons,List.append_assoc,List.singleton_append] using done_

end Paper7.NormalBarrier.SparseWalshCI.RecordScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordScan.input_bits

