import Paper7.NormalBarrierSparseWalshCITapeSignedBuckets
import Paper7.NormalBarrierSparseWalshCITapeReturnedBank

/-! Duplicate the bare input before the actual measuring computation.
A real pair writer puts the saved input first and the long result
second so that the streaming decoder reads its parameters before
the first observation. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SavedSource
open WordSimulation.MultiTape NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def device (D:Decider) (i:Fin D.k):=PairMedia.joined (withSource D) (saved D) (value D i) (saved_ne D i)
def port (D:Decider) (i:Fin D.k):Fin (device D i).k:=PairMedia.destination (withSource D) (saved D) (value D i) (saved_ne D i)
set_option maxRecDepth 5000 in
theorem paired (D:Decider) (i:Fin D.k) (xs ys:List Bool) (t W:ℕ)
    (run_:FileCall.Returns D i (Fields.word xs) (Fields.word ys) t W):
    ∃u≤8*xs.length+2*ys.length+t+13,FileCall.Returns (device D i) (port D i)
      (Fields.word xs) (Fields.word (Files.pair xs ys)) u u := by
  let x:=Fields.word xs;let y:=Fields.word ys
  obtain ⟨d,cd,first,head,file,origHead,origFile⟩:=duplicated x
  obtain ⟨v,cv,ready,right,left⟩:=postcall Preparation.duplicate D copyPort x x d t first head
    (fun z b=>congrArg (fun m=>m z b) file) run_.1
  obtain ⟨rh,rt⟩:=right i
  obtain ⟨lh,lw⟩:=left originalPort (by decide)
  obtain ⟨u,cu,st,zero,content⟩:=PairMedia.collected (withSource D) (saved D) (value D i) (saved_ne D i) x x y v ready
    (lh.trans origHead) (lw.trans origFile) (rh.trans run_.2.1) (rt.trans (funext (fun z=>funext (run_.2.2.1 z))))
  have ans:Fields.word (Counter.Tagged.pairWord (Fields.bits x) (Fields.bits y))=Fields.word (Files.pair xs ys):=by simp only [x,y,Fields.bits_word]
  rw [ans] at content
  refine ⟨u,?_,FileCall.from_clock _ _ _ _ u ⟨st,zero,fun z b=>congrArg (fun a=>a z b) content⟩⟩
  change u≤v+1+(5*xs.length+2*ys.length+6) at cu;change d≤3*xs.length+5 at cd;omega

theorem returned (t:ℕ) (positive:0<t):∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:TapeSeed.Origin,
    let N:=2^(p.B t)
    ∃u≤N*(A*(p.source.length+1)^e),FileCall.Returns D o (Fields.word p.source)
      (Fields.word (Files.pair p.source (p.spectra t))) u u := by
  obtain ⟨D,i,A,e,work⟩:=TapeSeed.spectra_from_source t positive
  have poly:PolyBound (fun n=>10*n+3*(A*(n+1)^e)+13):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨device D i,port D i,K,k,?_⟩;intro p
  let n:=p.source.length;let N:=2^(p.B t);let a:=A*(n+1)^e
  obtain ⟨s,cs,original⟩:=work p
  have sz:=Preparation.Decoder.size (show Preparation.Decoder.At D i (Fields.word p.source) (Fields.word (p.spectra t)) s from
    ⟨s,le_rfl,original.1,original.2.1,original.2.2.1⟩)
  change (p.spectra t).length≤n+s at sz
  obtain ⟨u,cu,h⟩:=paired D i p.source (p.spectra t) s _ original
  have aux:=Nat.le_mul_of_pos_left (10*n+13) (by exact Nat.two_pow_pos (p.B t):0<N)
  change s≤N*a at cs
  refine ⟨u,le_trans ?_ (Nat.mul_le_mul_left N (rate n)),h⟩
  change u≤N*(10*n+3*a+13)
  have id_:N*(10*n+3*a+13)=N*(10*n+13)+3*(N*a):=by ring
  rw [id_];change u≤8*n+2*(p.spectra t).length+s+13 at cu;omega

end Paper7.NormalBarrier.SparseWalshCI.SavedSource
#print axioms Paper7.NormalBarrier.SparseWalshCI.SavedSource.returned

