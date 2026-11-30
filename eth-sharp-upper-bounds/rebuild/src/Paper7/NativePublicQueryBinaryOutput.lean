import Paper7.NativePublicQueryBinarySource
import Paper7.WordMultiTapeRawFileMeaning
import Paper7.NativeBooleanOutputBits

/-! The genuine two-pass printer is replayed from its original binary
source; its complete symbol output is returned as one ordinary bit file. -/
namespace Paper7.NativeBoolean.ParameterStream
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open CircuitLanguages CircuitLanguages.Preparation


@[irreducible] def binaryFamily (H T : Printer Symbol (k+1)) (hk:k≤123) (C e : ℕ):Family 1:=
  RawFile.family (machine H T hk) (rawControl H T hk) (sourceTape H T) (outputTape H T) C e

def selectionFor (_M : Machine q k 7) (C e : ℕ):FamilyFile.Selection 1:=RawFile.choose q k 7 C e

def binarySelection (H T : Printer Symbol (k+1)) (hk:k≤123) (C e : ℕ):FamilyFile.Selection 1:=
  selectionFor (machine H T hk) C e

theorem binary_output (H T : Printer Symbol (k+1)) (hk:k≤123) (C e : ℕ) (v : Fin k→ℕ) (pre : List Bool) (t : ℕ)
    (time : t≤C*((binarySource hk v pre).1+1)^e) (done_ : Produced H T hk v pre t)
    (live : Symbol.blank∉output H T v pre) :
    FamilyFile.original (binaryFamily H T hk C e) (binarySelection H T hk C e) (binarySource hk v pre)=
      (output H T v pre).flatMap (fun s=>List.ofFn (digits s)):=by
  let xs:=sourceFile v pre
  let ys:=output H T v pre
  let clock:=C*((binarySource hk v pre).1+1)^e
  have same : MultiTape.run (machine H T hk) (boot H T hk v pre) clock=MultiTape.run (machine H T hk) (boot H T hk v pre) t:=
    ScatteredInput.held _ _ _ _ time done_.2.2
  have meaning (j : ℕ) (_hj : j≤clock) (h : Fin 7) :
      (MultiTape.run (machine H T hk) (FlattenedInput.config (rawControl H T hk) (sourceTape H T) (alphabet (by omega:k+1≤124)).put xs) clock).tape
        (outputTape H T) j h=BinaryCode.digit (Streaming.sym .blank ys j) h.val:=by
    rw [←raw_boot,same,BinaryCode.digit_at]
    exact congrFun (done_.2.1 j) h
  have emitted:=RawFile.original (machine H T hk) (rawControl H T hk) (sourceTape H T) (outputTape H T) C e
    (alphabet (by omega:k+1≤124)).put xs (fun j h=>BinaryCode.digit (Streaming.sym .blank ys j) h) (by decide) (alphabet_blank _) meaning
  have size : ys.length≤clock+1:=(produced_length H T hk v pre t done_).trans (Nat.le_succ_of_le time)
  rw [binaryFamily]
  exact emitted.trans (BinaryCode.padded_file ys (clock+1) size live)

#print axioms binary_output
end Paper7.NativeBoolean.ParameterStream
