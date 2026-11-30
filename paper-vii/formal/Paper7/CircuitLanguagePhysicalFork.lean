import Paper7.CircuitLanguagePhysicalOutputs

/-! Run any fixed transducer on a real duplicate. Its arbitrary private
work cannot modify the original input tape. At halt the original and
the computed word are both available at their respective origins. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter ReductionLanguages WordSimulation.MultiTape

def withSource (D : Decider) := call duplicate copyPort D
def saved (D : Decider) : Fin (withSource D).k := originalPort.castAdd D.k
def value (D : Decider) (out : Fin D.k) : Fin (withSource D).k := slot copyPort out

theorem saved_ne (D : Decider) (out : Fin D.k) : saved D≠value D out := by
  intro same
  have n:=congrArg Fin.val same
  by_cases zero : out.val=0
  · change 0=(slot copyPort out).val at n
    rw [slot,if_pos zero] at n
    change (0:ℕ)=1 at n
    omega
  · change 0=(slot copyPort out).val at n
    rw [slot,if_neg zero] at n
    change 0=15+out.val at n
    omega

theorem both (D : Decider) (out : Fin D.k) (f : Input→Input) (P : ℕ→ℕ)
    (printer : PrintsWithin D out f P) (x : Input) :
    ∃t≤3*x.1+5+1+P x.1,let C:=run (withSource D).machine ((withSource D).initial x) t
      (withSource D).stopped C ∧ C.head (value D out)=0 ∧ C.tape (value D out)=RawWriter.sourceCell (f x) ∧
        C.head (saved D)=0 ∧ C.tape (saved D)=RawWriter.sourceCell x := by
  obtain ⟨t,it,first,head,file,origHead,orig⟩:=duplicated x
  obtain ⟨s,le,next,start,output⟩:=printer x
  obtain ⟨u,clock,done,right,left⟩:=postcall duplicate D copyPort x x t s first head
    (fun z b=>congrArg (fun h=>h z b) file) next
  obtain ⟨rightHead,rightTape⟩:=right out
  obtain ⟨leftHead,leftTape⟩:=left originalPort (by decide)
  exact ⟨u,by omega,done,rightHead.trans start,rightTape.trans (funext (fun z=>funext (output z))),
    leftHead.trans origHead,leftTape.trans orig⟩

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.both
