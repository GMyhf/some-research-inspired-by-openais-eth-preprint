import Paper7.NormalBarrierSparseWalshCITapeByteRows
import Paper7.NormalBarrierSparseWalshCITapeFixedPrefix

/-! An ordinary short-state transducer can update and emit a short
word on each individual bit of a long bare input. Its initial typed
state is fixed. The ordinary running time is linear in the external
input/output volumes and polynomial in the maximum local width. -/
namespace Paper7.NormalBarrier.SparseWalshCI.ByteFold
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem size (x:Word):(ByteRows.rows x).length=3*x.length:=by
  induction x with | nil=>rfl | cons b xs ih=>change (ByteRows.rows xs).length+1+1+1=3*(xs.length+1);omega

theorem physical (f:TapeFold.Spec S Bool) (s:S) (row:∀b,f.row b=[b]) (local_:TapeFold.Ordinary f):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (x:Word),
    TapeFold.sizes f M s x→(f.begin_ s).length≤M→(f.end_ (TapeFold.process f s x).1).length≤M→
    let y:=TapeFold.result f s x
    ∃t≤(x.length+y.length+1)*(A*(M+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,i,A,prep⟩:=ByteRows.physical
  let pre:=Scratch.Map.pairs (f.state s)
  obtain ⟨F,j,B,append_⟩:=FixedPrefix.run pre
  obtain ⟨G,h,C,c,go⟩:=TapeFold.physical f local_
  let S:=call D i F;let out:=slot i j
  have poly:PolyBound (fun m=>A+3*B+(pre.length+5)*(C*(m+1)^c)+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,e,rate⟩:=poly
  refine ⟨call S out G,slot out h,P,e,?_⟩;intro M x fit begin_ end_
  let y:=TapeFold.result f s x
  obtain ⟨t,pt,st⟩:=prep x
  obtain ⟨u,pu,su⟩:=append_ (ByteRows.file x)
  obtain ⟨v,pv,sv⟩:=go M s x fit begin_ end_
  have r:f.row=ByteRows.row:=funext row
  have source:pre++ByteRows.file x=TapeFold.file f s x:=by
    simp only [TapeFold.file,RecordScan.file,r,Scratch.Map.record,ByteRows.file,ByteRows.rows,pre,List.append_assoc,List.singleton_append]
  rw [source] at su
  obtain ⟨w,pw,sw⟩:=FileCall.executed D i F j _ _ _ _ _ _ _ st su
  obtain ⟨z,pz,sz⟩:=FileCall.executed S out G h _ _ _ _ _ _ _ sw sv
  let n:=x.length+y.length+1
  have len:(ByteRows.file x).length=3*x.length+1:=by simp only [ByteRows.file,List.length_cons,size]
  have s1:t≤n*A:=pt.trans (Nat.mul_le_mul_right _ (by dsimp [n];omega))
  have s2:u≤n*(3*B):=by
    apply pu.trans;rw [len,←Nat.mul_assoc n 3 B];apply Nat.mul_le_mul_right;dsimp [n];omega
  have obs:(TapeFold.file f s x).length+y.length+4≤n*(pre.length+5):=by
    rw [←source,List.length_append,len];dsimp [n];nlinarith [Nat.zero_le (x.length*pre.length),Nat.zero_le (y.length*pre.length)]
  have s3:v≤n*((pre.length+5)*(C*(M+1)^c)):=by
    apply pv.trans;rw [←Nat.mul_assoc n _ _];exact Nat.mul_le_mul_right _ obs
  refine ⟨z,le_trans ?_ (Nat.mul_le_mul_left n (rate M)),TapeSort.clock sz⟩
  change z≤n*(A+3*B+(pre.length+5)*(C*(M+1)^c)+2)
  rw [Nat.mul_add n _ 2,Nat.mul_add n _ ((pre.length+5)*(C*(M+1)^c)),Nat.mul_add n A _]
  have pos:0<n:=Nat.succ_pos _;omega

end Paper7.NormalBarrier.SparseWalshCI.ByteFold
#print axioms Paper7.NormalBarrier.SparseWalshCI.ByteFold.physical

