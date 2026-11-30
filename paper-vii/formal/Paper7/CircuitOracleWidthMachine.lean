import Paper7.CircuitLanguagePhysicalPair
import Paper7.CircuitLanguageLengthBinary

/-! The C6b width hypothesis in its stated ordinary bit-machine
form. Both input and output use bare canonical binary numerals, and
the polynomial clock measures the numeric argument. The derived
machine reads the original arbitrary row and returns the width paired
with all of its original bits. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.WidthMachine
open Preparation ReductionLanguages WordSimulation.MultiTape

structure Computes (w : ℕ→ℕ) where
  device : Decider
  out : Fin device.k
  price : ℕ→ℕ
  polynomial : PolyBound price
  writes : ∀n,∃t≤price n,let C:=run device.machine (device.initial (BinaryLength.natInput n)) t
    device.stopped C ∧ C.head out=0 ∧ ∀z b,C.tape out z b=RawWriter.sourceCell (BinaryLength.natInput (w n)) z b

def evaluation (H : Computes w) := Preparation.call (warm BinaryLength.program) (port 13) H.device
def result (H : Computes w) : Fin (evaluation H).k := Preparation.slot (port 13) H.out
def widthWord (w : ℕ→ℕ) (x : Input) := BinaryLength.natInput (w x.1)
def time (H : Computes w) (n : ℕ) := BinaryLength.full n+1+H.price n

theorem evaluated (H : Computes w) : PrintsWithin (evaluation H) (result H) (widthWord w) (time H) := by
  intro x
  obtain ⟨t,le,done,head,word⟩:=BinaryLength.physical x
  obtain ⟨u,lu,halt,zero,wrote⟩:=H.writes x.1
  obtain ⟨h,price,stop,view,_⟩:=postcall _ H.device (port 13) x (BinaryLength.natInput x.1) t u done head word halt
  obtain ⟨rh,rt⟩:=view H.out
  exact ⟨h,by unfold time;omega,stop,rh.trans zero,fun z b=>(congrArg (fun m=>m z b) rt).trans (wrote z b)⟩

def pair (H : Computes w) := PairMedia.pack (evaluation H) (result H)
def output (H : Computes w) : Fin (pair H).k := PairMedia.port (evaluation H) (result H)
def media (w : ℕ→ℕ) (x : Input) := Fields.word (Tagged.pairWord (BinaryLength.digits (w x.1)) (Fields.bits x))
def fileTime (H : Computes w) := PairMedia.cost (time H) (fun n=>w n+1)

theorem packed (H : Computes w) : PrintsWithin (pair H) (output H) (media w) (fileTime H) := by
  have size (x : Input) : (widthWord w x).1≤w x.1+1 := by
    change (CircuitEncoding.Code.field (Fields.width (w x.1)) (w x.1)).length≤_
    rw [CircuitEncoding.Code.field_length]
    exact Nat.add_le_add_right (Nat.log2_le_self _) _
  have P:=PairMedia.packed _ _ _ _ (fun n=>w n+1) (evaluated H) size
  intro x
  have bytes : PairMedia.combined (widthWord w) x=media w x := by
    unfold PairMedia.combined media widthWord BinaryLength.natInput;rw [Fields.bits_word]
  rw [←bytes];exact P x

theorem cost (H : Computes w) (width : PolyBound w) : PolyBound (fileTime H) :=
  PairMedia.polynomial ((BinaryLength.polynomial.add (PolyBound.constant 1)).add H.polynomial)
    (width.add (PolyBound.constant 1))

end Paper7.CircuitLanguages.Relativized.Counter.WidthMachine
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthMachine.packed
