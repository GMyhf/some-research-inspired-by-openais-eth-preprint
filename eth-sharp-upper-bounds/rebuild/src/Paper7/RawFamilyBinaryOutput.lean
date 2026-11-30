import Paper7.RawFamilyBinarySource
import Paper7.WordMultiTapeRawPairMeaning

/-! A fixed ordinary standard transducer returns the original raw
family source and the complete genuine terminal RAM window together.
Both source and output are actual head-zero files. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Interpreter

def binaryFamily (F : Family k) (hk : k≤252) (C e : ℕ):Family 1:=
  RawPair.family (machine F hk) (control F hk) (sourceTape F) (memory F) 0 C e
def selectionFor (_M : Machine q K B) (C e : ℕ):FamilyFile.Selection 1:=RawPair.choose q K B C e
def binarySelection (F : Family k) (hk : k≤252) (C e : ℕ):FamilyFile.Selection 1:=
  selectionFor (machine F hk) C e

theorem binary_output (F : Family k) (hk : k≤252) (C e : ℕ) (v : Fin k→ℕ) (xs : List Bool)
    (t : ℕ) (time : t≤C*((binarySource hk v xs).1+1)^e)
    (halt : (machine F hk).table[MultiTape.code (MultiTape.read (run (machine F hk) (boot F hk (file v xs)) t))]=none)
    (data : ∀z,(run (machine F hk) (boot F hk (file v xs)) t).tape (memory F) z 0=
      rows 0 (DNNF.OrdinaryTree.SparseOrder.SourceTape.input xs) (F.rows v) z):
    FamilyFile.original (binaryFamily F hk C e) (binarySelection F hk C e) (binarySource hk v xs)=
      Fields.bits (pair (binarySource hk v xs)
        (fun i : Fin (C*((binarySource hk v xs).1+1)^e+1)=>
          rows 0 (DNNF.OrdinaryTree.SparseOrder.SourceTape.input xs) (F.rows v) i.val)):=by
  let clock:=C*((binarySource hk v xs).1+1)^e
  have same:run (machine F hk) (boot F hk (file v xs)) clock=
      run (machine F hk) (boot F hk (file v xs)) t:=ScatteredInput.held _ _ _ _ time halt
  have emitted:=RawPair.original (machine F hk) (control F hk) (sourceTape F) (memory F) 0 C e
    (alphabet hk).put (file v xs) (by decide) (alphabet_blank hk)
  rw [←raw_boot] at emitted
  change FamilyFile.original (binaryFamily F hk C e) (binarySelection F hk C e) (binarySource hk v xs)=
    Fields.bits (pair (binarySource hk v xs)
      (fun i : Fin (clock+1)=>(run (machine F hk) (boot F hk (file v xs)) clock).tape (memory F) i.val 0)) at emitted
  rw [same] at emitted
  simp_rw [data] at emitted
  exact emitted

theorem files (F : Family k) (hk : k≤252):
    ∃C e : ℕ,∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃A d : ℕ,
      Preparation.PrintsWithin D out f (fun n=>A*(n+1)^d) ∧
      ∀(v : Fin k→ℕ) (xs : List Bool),f (binarySource hk v xs)=
        pair (binarySource hk v xs)
          (fun i : Fin (C*((binarySource hk v xs).1+1)^e+1)=>
            rows 0 (DNNF.OrdinaryTree.SparseOrder.SourceTape.input xs) (F.rows v) i.val):=by
  obtain ⟨C,e,clocked⟩:=binary_clock F hk
  let P:=binaryFamily F hk C e
  let s:=binarySelection F hk C e
  obtain ⟨A,d,printed⟩:=FamilyFile.files P s
  refine ⟨C,e,FamilyFile.transducer P s,FamilyFile.output P s,_,A,d,printed,?_⟩
  intro v xs
  obtain ⟨t,ht,data,halt⟩:=clocked v xs
  have text_:=binary_output F hk C e v xs t ht halt data
  rw [text_,Fields.word_bits]

#print axioms binary_output
#print axioms files
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
