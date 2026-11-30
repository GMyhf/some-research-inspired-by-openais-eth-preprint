import Paper7.NativeDfsPairSpace

/-! Preserve the whole caller state around an unrestricted real
external computation. The resumed assembler receives one standard
pair consisting of the actual output and the original state. -/
namespace Paper7.NativeDfsControl.FileCall
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem saved_pair (D:Decider) (i:Fin D.k) (x y:Input) (t W:ℕ) (step_:Returns D i x y t W):
    ∃u≤3*x.1+5+1+t+1+PairMedia.fee y.1 x.1,
      Returns (PairMedia.pack D i) (PairMedia.port D i) x (Fields.word (Counter.Tagged.pairWord (Fields.bits y) (Fields.bits x))) u
        (max (3*x.1+5) W+PairMedia.fee y.1 x.1):=by
  obtain ⟨d,clock,halt,head,dfile,originalHead,originalFile⟩:=duplicated x
  have dup:=from_clock duplicate copyPort x x d ⟨halt,head,fun z b=>congrArg (fun m=>m z b) dfile⟩
  obtain ⟨n,_,exec⟩:=executed duplicate copyPort D i x x y d t d W dup step_
  obtain ⟨s,_,ready,right,left⟩:=postcall duplicate D copyPort x x d t halt head (fun z b=>congrArg (fun m=>m z b) dfile) step_.1
  let E:=withSource D;let S:=run E.machine (E.initial x) s
  have bound:Contained E.machine (E.initial x) s (max (3*x.1+5) W):=by
    let small:=forever E.machine (E.initial x) n s (max d W) exec.1 exec.2.2.2
    intro j hj h;have a:=small j hj h;exact ⟨by omega,by omega⟩
  have a:=right i;have b:=left originalPort (by decide)
  have hq:S.head (value D i)=0:=a.1.trans step_.2.1
  have tq:S.tape (value D i)=RawWriter.sourceCell y:=a.2.trans (funext (fun z=>funext (step_.2.2.1 z)))
  have hx:S.head (saved D)=0:=b.1.trans originalHead
  have tx:S.tape (saved D)=RawWriter.sourceCell x:=b.2.trans originalFile
  have space:=pair_bound E (value D i) (saved D) (Ne.symm (saved_ne D i)) x y x s (max (3*x.1+5) W)
    ready bound hq tq hx tx
  obtain ⟨u,hu,did,hp,data⟩:=Decoder.packed (show Decoder.At D i x y t from ⟨t,le_rfl,step_.1,step_.2.1,step_.2.2.1⟩)
  exact ⟨u,hu,did,hp,data,space u⟩

end Paper7.NativeDfsControl.FileCall
#print axioms Paper7.NativeDfsControl.FileCall.saved_pair
