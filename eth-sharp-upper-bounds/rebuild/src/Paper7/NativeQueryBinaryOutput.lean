import Paper7.NativeQueryBinarySource
import Paper7.WordMultiTapeRawFileMeaning
import Paper7.NativeBooleanOutputBits

/-! The genuine two-pass printer is replayed from its original binary
source; its complete symbol output is returned as one ordinary bit file. -/
namespace Paper7.NativeBoolean.QueryStream
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open CircuitLanguages CircuitLanguages.Preparation
open NativeArithmeticFile.Transpose (alphabet)

@[irreducible] def binaryFamily (H T : Printer Symbol 5) (C e : ℕ):Family 1:=
  RawFile.family (machine H T) (rawControl H T) (sourceTape H T) (outputTape H T) C e

def selectionFor (_M : Machine q k 7) (C e : ℕ):FamilyFile.Selection 1:=RawFile.choose q k 7 C e

def binarySelection (H T : Printer Symbol 5) (C e : ℕ):FamilyFile.Selection 1:=
  selectionFor (machine H T) C e

theorem binary_output (H T : Printer Symbol 5) (C e : ℕ) (v : Fin 4→ℕ) (pre : List Bool) (t : ℕ)
    (time : t≤C*((binarySource v pre).1+1)^e) (done_ : Produced H T v pre t)
    (live : Symbol.blank∉output H T v pre) :
    FamilyFile.original (binaryFamily H T C e) (binarySelection H T C e) (binarySource v pre)=
      (output H T v pre).flatMap (fun s=>List.ofFn (digits s)):=by
  let xs:=sourceFile v pre
  let ys:=output H T v pre
  let clock:=C*((binarySource v pre).1+1)^e
  have same : MultiTape.run (machine H T) (boot H T v pre) clock=MultiTape.run (machine H T) (boot H T v pre) t:=
    ScatteredInput.held _ _ _ _ time done_.2.2
  have meaning (j : ℕ) (_hj : j≤clock) (h : Fin 7) :
      (MultiTape.run (machine H T) (FlattenedInput.config (rawControl H T) (sourceTape H T) alphabet.put xs) clock).tape
        (outputTape H T) j h=BinaryCode.digit (Streaming.sym .blank ys j) h.val:=by
    rw [←raw_boot,same,BinaryCode.digit_at]
    exact congrFun (done_.2.1 j) h
  have emitted:=RawFile.original (machine H T) (rawControl H T) (sourceTape H T) (outputTape H T) C e
    alphabet.put xs (fun j h=>BinaryCode.digit (Streaming.sym .blank ys j) h) (by decide) rfl meaning
  have size : ys.length≤clock+1:=(produced_length H T v pre t done_).trans (Nat.le_succ_of_le time)
  rw [binaryFamily]
  exact emitted.trans (BinaryCode.padded_file ys (clock+1) size live)

#print axioms binary_output
end Paper7.NativeBoolean.QueryStream
