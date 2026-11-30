import Paper7.NormalBarrierQuotientSliceTable
import Paper7.NativeDfsSavedCallback

/-! Two fixed ordinary programs read the same original input. Their two
genuine result tapes are joined in the requested order. The copying and
pair serialization costs are linear even for exponentially long results. -/
namespace Paper7.NormalBarrier.QuotientRecovery.ParallelFiles
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl Relativized

def pairer (A : Decider) (B : Decider) := call (withSource A) (saved A) B
def left (A : Decider) (a : Fin A.k) (B : Decider) : Fin (pairer A B).k := (value A a).castAdd B.k
def right (A : Decider) (B : Decider) (b : Fin B.k) : Fin (pairer A B).k := Preparation.slot (saved A) b
theorem separate (A : Decider) (a : Fin A.k) (B : Decider) (b : Fin B.k) : left A a B ≠ right A B b := by
  intro eq_
  have gone := disjoint_right (saved A) (value A a) B.k (Ne.symm (saved_ne A a))
  change (rightLayout (saved A) B.k).lookup (left A a B) = none at gone
  rw [eq_] at gone
  have inside := (rightLayout (saved A) B.k).lookup_slot b
  change (rightLayout (saved A) B.k).lookup (right A B b) = some b at inside
  rw [inside] at gone; contradiction

def device (A : Decider) (a : Fin A.k) (B : Decider) (b : Fin B.k) :=
  PairMedia.joined (pairer A B) (left A a B) (right A B b) (separate A a B b)
def port (A : Decider) (a : Fin A.k) (B : Decider) (b : Fin B.k) : Fin (device A a B b).k :=
  PairMedia.destination (pairer A B) (left A a B) (right A B b) (separate A a B b)

theorem both (A : Decider) (a : Fin A.k) (B : Decider) (b : Fin B.k) (x y z : Input) (t v W Z : ℕ)
    (first : FileCall.Returns A a x y t W) (second : FileCall.Returns B b x z v Z) :
    let P := 3*x.1+8+t+v+PairMedia.fee y.1 z.1
    ∃ u ≤ P, FileCall.Returns (device A a B b) (port A a B b) x
      (Fields.word (Counter.Tagged.pairWord (Fields.bits y) (Fields.bits z))) u P := by
  obtain ⟨d,clock,halt,head,dfile,originalHead,originalFile⟩ := duplicated x
  obtain ⟨s,cs,ready,firstPorts,kept⟩ := postcall duplicate A copyPort x x d t halt head
    (fun z b => congrArg (fun m => m z b) dfile) first.1
  let E := withSource A
  let S := run E.machine (E.initial x) s
  have firstHead : S.head (value A a)=0 := (firstPorts a).1.trans first.2.1
  have firstFile : S.tape (value A a)=RawWriter.sourceCell y :=
    (firstPorts a).2.trans (funext (fun z => funext (first.2.2.1 z)))
  have hold := kept originalPort (by decide)
  have savedHead : S.head (saved A)=0 := hold.1.trans originalHead
  have savedFile : S.tape (saved A)=RawWriter.sourceCell x := hold.2.trans originalFile
  obtain ⟨h,ch,done_,next,prior⟩ := postcall E B (saved A) x x s v ready savedHead
    (fun z b => congrArg (fun m => m z b) savedFile) second.1
  have stay := prior (value A a) (Ne.symm (saved_ne A a))
  obtain ⟨u,cu,end_,home,file⟩ := PairMedia.collected (pairer A B) (left A a B) (right A B b)
    (separate A a B b) x y z h done_ (stay.1.trans firstHead) (stay.2.trans firstFile)
    ((next b).1.trans second.2.1) ((next b).2.trans (funext (fun z => funext (second.2.2.1 z))))
  have cap : u≤3*x.1+8+t+v+PairMedia.fee y.1 z.1 := by omega
  have exact_ := FileCall.from_clock (device A a B b) (port A a B b) _ _ u
    ⟨end_,home,fun z b => congrArg (fun m => m z b) file⟩
  exact ⟨u,cap,Files.space_mono exact_ cap⟩

end Paper7.NormalBarrier.QuotientRecovery.ParallelFiles

#print axioms Paper7.NormalBarrier.QuotientRecovery.ParallelFiles.both
