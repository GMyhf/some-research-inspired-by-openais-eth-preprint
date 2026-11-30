import Paper7.CircuitOracleWitnessConcat
import Paper7.CircuitOracleCompactPadPrepare
import Paper7.CircuitOracleCompactOverlayFile

namespace Paper7.CircuitLanguages.Relativized.WitnessSource
open WordSimulation.MultiTape Preparation Counter Gates CompactWords ReductionLanguages

def bank:=Preparation.call CompactPad.blankMachine CompactPad.src CompactOutput.marker
def marked:Fin bank.k:=Preparation.slot CompactPad.src CompactOutput.markOut
def blank:Fin bank.k:=CompactPad.out.castAdd CompactOutput.marker.k
theorem disjoint:marked≠blank:=Ne.symm (CompactPad.separate (show CompactPad.out≠CompactPad.src by decide) _)
def joined:=ConcatMedia.joiner bank marked blank disjoint
def out:Fin joined.k:=ConcatMedia.output bank marked blank disjoint
def file (c : Circuit w):=MarkScan.markedFile c++List.replicate (w+1) false

theorem size (c : Circuit w):(file c).length=3*(File.write c).length+w+1:=by rw [file,List.length_append,MarkScan.full_size,List.length_replicate];omega
theorem memory (c : Circuit w):Streaming.sym false (file c)=CompactWords.memory (MarkScan.entries c):=by
  funext z
  simp only [file,CompactWords.memory,MarkScan.packed,Streaming.sym]
  by_cases neg:z<0
  · simp only [neg,ite_true]
  · simp only [neg,ite_false,Overlay.pad_data]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem printed:∃C e : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c)
    ∃t≤C*(x.1+w+1)^e,let S:=run joined.machine (joined.initial x) t
    joined.stopped S ∧ S.head out=0 ∧ S.tape out=RawWriter.sourceCell (Fields.word (file c)):=by
  obtain ⟨k,d,left⟩:=CompactPad.initialized
  obtain ⟨p,g,right⟩:=MarkScan.printed
  let B:=fun n : ℕ=>k*(n+1)^d+1+p*(n+1)^g+1+(2*(3*n)+2*(n+1)+3)
  have p_:PolyBound B:=by
    unfold B
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,bound⟩:=p_
  refine ⟨C,e,?_⟩;intro w c
  let x:=Fields.word (File.write c)
  let y:=Fields.word (MarkScan.markedFile c)
  let z:=Fields.word (List.replicate (w+1) false)
  obtain ⟨n,hn,halt,ph,pt,sh,st⟩:=left c
  obtain ⟨u,hu,stop,mh,mt⟩:=right c
  obtain ⟨v,hv,ready,ports,saved⟩:=Preparation.postcall CompactPad.blankMachine CompactOutput.marker CompactPad.src x x n u halt sh
    (fun pos j=>congrFun (congrFun st pos) j) stop
  obtain ⟨ah,at_⟩:=ports CompactOutput.markOut
  obtain ⟨bh,bt⟩:=saved CompactPad.out (by decide)
  obtain ⟨t,ht,ended,home,wrote⟩:=ConcatMedia.joined bank marked blank disjoint x y z v ready
    (ah.trans mh) (at_.trans (funext (fun pos=>funext (mt pos)))) (bh.trans ph) (bt.trans pt)
  have m:y.1=3*x.1:=MarkScan.full_size c
  have pad:z.1=w+1:=List.length_replicate
  have mono: x.1+1≤x.1+w+1:=by omega
  have upper:u≤p*(x.1+w+1)^g:=hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mono g))
  have fee:ConcatMedia.fee y.1 z.1≤2*(3*(x.1+w))+2*(x.1+w+1)+3:=by rw [ConcatMedia.fee,m,pad];omega
  have clock:t≤B (x.1+w):=by dsimp only [B];change n≤k*(x.1+w+1)^d at hn;omega
  refine ⟨t,clock.trans (bound _),ended,home,?_⟩
  simpa only [y,z,Fields.bits_word,file] using wrote

end Paper7.CircuitLanguages.Relativized.WitnessSource
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSource.printed

