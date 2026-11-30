import Paper7.NormalBarrierSparseWalshCITapeRecordRow
import Paper7.NormalBarrierSparseWalshCITapeRecordLocal

/-! One ordinary finite machine folds all rows, retains only the short
state between rows, handles the first blank and rewinds the entire
result. Its time is linear in the long input and output volumes. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RecordScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem terminate (f:Ops) (M:ℕ) (x y s:Word) (c:Pos)
    (al:Aligned c (readState true s []) x.length y) (sp:s.length≤M) (last:(f.end_ s).length≤M):
    ∃z,Duplex.Path (driver f) x (room M) c z ((f.end_ s).length+2) ∧ z.done_=true ∧
      z.out=y++f.end_ s ∧ (code z.state).length≤room M := by
  let q:=f.end_ s
  let m:=readState true s []
  let done_:Buffer:={m with closing:=true}
  let next_:Buffer:={done_ with pending:=q}
  have blank:Duplex.media x x.length 1=false:=Relativized.Counter.after_cell (Fields.word x)
  have op:event f m (Duplex.media x x.length 1) (Duplex.media x x.length 0)=ret next_ false false:=by rw [blank];rfl
  obtain ⟨v,one,ready⟩:=byte f x M al ⟨sp,Nat.zero_le _,Nat.zero_le _⟩ next_ false none op
  have head_:Aligned v next_ x.length y:=by simpa only [Duplex.advance,Bool.false_eq_true,if_false,add_zero,Option.toList_none,List.append_nil] using ready
  obtain ⟨u,output_,state⟩:=drain f x M done_ q x.length y v head_ ⟨sp,Nat.zero_le _,last⟩
  have output:Aligned u done_ x.length (y++q):=state
  let z:=Duplex.next (driver f) x u
  have final_:Duplex.Path (driver f) x (room M) u z 1:=Duplex.Path.single _ _ _ _ output.2.2.2 (by rw [output.1];exact fits ⟨sp,Nat.zero_le _,Nat.zero_le _⟩)
  have tick:(driver f).tick u.state (Duplex.media x u.pos 1) (Duplex.media x u.pos 0)=ret done_ false true:=by rw [output.1];rfl
  have good:Bounded done_ M:=⟨sp,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨z,(show 1+(q.length+1)=q.length+2 by omega) ▸ one.chain (output_.chain final_),?_,?_,?_⟩
  · dsimp only [z,Duplex.next];rw [tick];rfl
  · dsimp only [z,Duplex.next];rw [tick];exact output.2.2.1
  · dsimp only [z,Duplex.next];rw [tick];exact fits good

def file (s:Word) (rs:List Word):=Scratch.Map.record s++Scratch.Map.records rs
def result (f:Ops) (s:Word) (rs:List Word):=let z:=process f s rs;f.begin_ s++(z.2++f.end_ z.1)
theorem full (f:Ops) (M:ℕ) (s:Word) (rs:List Word) (h:Sizes f M s rs) (head_:(f.begin_ s).length≤M) (last:(f.end_ (process f s rs).1).length≤M):
    let x:=file s rs
    let y:=result f s rs
    ∃z,Duplex.Path (driver f) x (room M) (Duplex.start (driver f)) z (x.length+y.length+3) ∧
      z.done_=true ∧ z.out=y ∧ (code z.state).length≤room M := by
  let x:=file s rs
  let initial:=Duplex.start (driver f)
  let v:=Duplex.next (driver f) x initial
  have boot:Duplex.Path (driver f) x (room M) initial v 1:=Duplex.Path.single _ _ _ _ rfl (Nat.zero_le _)
  have aligned:Aligned v (readState false [] []) 0 []:=⟨rfl,rfl,rfl,rfl⟩
  have sp:=h.stateBound rs
  obtain ⟨u,first,begin_⟩:=one_row f M false [] s [] (Scratch.Map.records rs) [] v aligned (Nat.zero_le _) sp sp head_
  obtain ⟨a,more,ending,fit⟩:=rows f M s rs (Scratch.Map.record s) (f.begin_ s) u begin_ h
  obtain ⟨b,done_,end_,out,held⟩:=terminate f M x (f.begin_ s++(process f s rs).2) (process f s rs).1 a ending fit last
  have total:1+((Scratch.Map.record s).length+(afterChunk f false [] s).length+
      ((Scratch.Map.records rs).length+(process f s rs).2.length+((f.end_ (process f s rs).1).length+2)))=
      x.length+(result f s rs).length+3:=by simp only [x,file,result,List.length_append,afterChunk,Bool.false_eq_true,if_false];omega
  exact ⟨b,total ▸ boot.chain (first.chain (more.chain done_)),end_,by simpa only [result,List.append_assoc] using out,held⟩

theorem physical (f:Ops) (real:Ordinary f):∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (s:Word) (rs:List Word),
    Sizes f M s rs→(f.begin_ s).length≤M→(f.end_ (process f s rs).1).length≤M→
    let x:=file s rs
    let y:=result f s rs
    ∃t≤(x.length+y.length+4)*(A*(M+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,o,K,k,run_⟩:=Duplex.physical (driver f) (realized f real)
  have poly:PolyBound (fun M=>K*(room M+1)^k+25):=by dsimp only [room];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨D,o,A,e,?_⟩;intro M s rs well head_ last
  let x:=file s rs;let y:=result f s rs;let n:=x.length+y.length+3
  obtain ⟨z,path,halt,out,small⟩:=full f M s rs well head_ last
  obtain ⟨t,cap,real_⟩:=run_ x n (room M) z path halt small
  rw [out] at real_
  refine ⟨t,?_,real_⟩
  change t≤(n+1)*(A*(M+1)^e)
  apply cap.trans;apply le_trans _ (Nat.mul_le_mul_left (n+1) (pay M))
  change 22+n*(K*(room M+1)^k)+n+2≤(n+1)*(K*(room M+1)^k+25)
  have simple (a b:ℕ):22+a*b+a+2≤(a+1)*(b+25):=by rw [Nat.add_mul,one_mul,Nat.mul_add];omega
  exact simple _ _

end Paper7.NormalBarrier.SparseWalshCI.RecordScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordScan.physical

