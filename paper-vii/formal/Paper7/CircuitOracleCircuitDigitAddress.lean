import Paper7.CircuitOracleCircuitDigitDimensions
import Paper7.CircuitOracleThinCountStages

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation CountBank CircuitPad Probes Gates ReductionLanguages WordSimulation.MultiTape

def digitBody (a : Exponent):Piece 14:=
  (CounterLayout.lift room (digitParser.thenDo (prefixCode [true]))).thenDo (.arith (operation a 1))
def digitTime (a : Exponent) (s B w h : ℕ):=digitRead s B w h+1+prefixFee s 1+1+charge a s w 1
def address (a : Exponent) (C : Gates.Circuit w) (j : ℕ):=
  derived (CircuitScheme.pad a.ticks) (CircuitScheme.Item.word ⟨w,C,some j⟩)
def size (s j : ℕ):=(Fields.natField j).length+s
def localTime (a : Exponent) (s B w j : ℕ):=let v:=size s j
  digitTime a v B w (Fields.natField j).length+(v+3)^2*2^(a.ticks w)+4

theorem address_size (a : Exponent) (C : Gates.Circuit w) (j : ℕ) (ok:w≤(File.write C).length):
    (address a C j).length=(size (File.write C).length j+3)^2*2^(a.ticks w):=by
  let I:CircuitScheme.Item:=⟨w,C,some j⟩
  have real_:CircuitScheme.width I.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item I ok,I]
  rw [address,derived_size _ _ (CircuitScheme.room ..)]
  change (I.word.length+2)^2*2^(a.ticks (CircuitScheme.width I.word))=_
  rw [real_]
  simp only [I,CircuitScheme.Item.word,List.length_cons,List.length_append,size]

theorem maps (a : Exponent) (C : Gates.Circuit w) (ok:w≤(File.write C).length) (j : ℕ):
    Scratch.Map.Valid (warm (digitBody a)) (port 14) (fun j=>packet j (File.write C)) (address a C)
      (localTime a (File.write C).length (CircuitEncoding.Code.width w C.gates) w) j:=by
  let A:=fun _ : Word=>false
  let I:CircuitScheme.Item:=⟨w,C,some j⟩
  let xs:=packet j (File.write C)
  let x:=Fields.word xs
  let s:=xs.length
  have read_:=digit_dimensions j C A
  have front:=prefix_run [true] xs w A
  have start_:=CounterLayout.run (run_join read_ front) room (fun _=>0)
  have init:CounterLayout.data room (fun _=>0) (Data.empty : Data 13)=Data.empty:=by
    change (⟨0,_,[]⟩:Data 14)=⟨0,_,[]⟩;congr 1;funext i;fin_cases i <;>rfl
  rw [init] at start_
  obtain ⟨u,hu,z,arithmetic,bytes⟩:=calculated a s w 1 (prepared [true] xs)
  have tail:=run_more (run_arith x A s arithmetic) hu
  have full:=run_join start_ tail
  obtain ⟨t,ht,halt,head_,cells⟩:=warmed full
  have real_:CircuitScheme.width I.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item I ok,I]
  have eq:z.out=address a C j:=by
    rw [bytes]
    change _=derived (CircuitScheme.pad a.ticks) I.word
    rw [derived,CircuitScheme.pad,real_]
    rfl
  change t≤digitTime a s _ w _+z.out.length+4 at ht
  change ∀p b, _=RawWriter.sourceCell (Fields.word z.out) p b at cells
  rw [eq,address_size a C j ok] at ht
  rw [eq] at cells
  have len:s=size (File.write C).length j:=List.length_append ..
  rw [len] at ht
  exact ⟨t,ht,halt,head_,cells⟩
end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.maps


