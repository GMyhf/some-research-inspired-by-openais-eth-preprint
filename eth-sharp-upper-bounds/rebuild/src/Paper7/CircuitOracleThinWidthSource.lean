import Paper7.CircuitOracleThinSquareInput

/-! With the original row retained on a protected tape, a single fixed
machine computes exactly the width at the squared payload-length
argument and returns its canonical numeral beside the original row. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinInput
open Preparation ReductionLanguages

def evaluated (H : WidthMachine.Computes w) (c : ℕ) :=
  call (warm (code c)) (port 13) (WidthMachine.evaluation H)
def result (H : WidthMachine.Computes w) : Fin (evaluated H c).k :=
  slot (port 13) (WidthMachine.result H)
def value (w : ℕ→ℕ) (c n : ℕ) := w (square n c)
def time (H : WidthMachine.Computes w) (c n : ℕ) := full c n+1+WidthMachine.time H (square n c)
def pair (H : WidthMachine.Computes w) (c : ℕ) := PairMedia.pack (evaluated H c) (result H)
def out (H : WidthMachine.Computes w) : Fin (pair H c).k := PairMedia.port (evaluated H c) (result H)
def fileTime (H : WidthMachine.Computes w) (c : ℕ) := PairMedia.cost (time H c) (fun n=>value w c n+1)

theorem actual (H : WidthMachine.Computes w) (c : ℕ) :
    PrintsWithin (evaluated H c) (result H) (WidthMachine.widthWord (value w c)) (time H c) := by
  have len (n : ℕ) : (word n c).1=square n c := List.length_replicate ..
  have E:=compose (written c) (WidthMachine.evaluated H)
    (W:=fun n=>WidthMachine.time H (square n c)) (fun x=>by rw [len])
  intro x
  have size : ((WidthMachine.widthWord w) ∘ fun x : Input=>word x.1 c) x=WidthMachine.widthWord (value w c) x := by
    change BinaryLength.natInput (w (word x.1 c).1)=BinaryLength.natInput (w (square x.1 c))
    rw [len]
  rw [←size]
  exact E x

theorem packed (H : WidthMachine.Computes w) (c : ℕ) :
    PrintsWithin (pair H c) (out H) (WidthMachine.media (value w c)) (fileTime H c) := by
  have size (x : Input) : (WidthMachine.widthWord (value w c) x).1≤value w c x.1+1 := by
    change (CircuitEncoding.Code.field _ _).length≤_
    rw [CircuitEncoding.Code.field_length]
    exact Nat.add_le_add_right (Nat.log2_le_self _) _
  have P:=PairMedia.packed _ _ _ _ (fun n=>value w c n+1) (actual H c) size
  intro x
  have bytes : PairMedia.combined (WidthMachine.widthWord (value w c)) x=WidthMachine.media (value w c) x := by
    unfold PairMedia.combined WidthMachine.media WidthMachine.widthWord BinaryLength.natInput;rw [Fields.bits_word]
  rw [←bytes];exact P x

theorem polynomial (H : WidthMachine.Computes w) (c : ℕ) (W : PolyBound w) : PolyBound (fileTime H c) := by
  have sq : PolyBound (fun n=>square n c) :=
    (((PolyBound.identity.add (PolyBound.constant c)).add (PolyBound.constant 2)).pow 2)
  have cost : PolyBound (WidthMachine.time H) :=
    (BinaryLength.polynomial.add (PolyBound.constant 1)).add H.polynomial
  exact PairMedia.polynomial (((poly c).add (PolyBound.constant 1)).add (cost.comp sq))
    ((W.comp sq).add (PolyBound.constant 1))

end Paper7.CircuitLanguages.Relativized.Counter.ThinInput
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinInput.packed
