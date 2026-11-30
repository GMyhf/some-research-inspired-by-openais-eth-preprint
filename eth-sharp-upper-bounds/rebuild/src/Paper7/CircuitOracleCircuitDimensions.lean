import Paper7.CircuitOracleCircuitRewind
import Paper7.CircuitOracleGateFile

/-! Read the actual fixed-width field of any explicit oracle DAG.
Leading zeroes in a legal binary width and unbounded declared input
counts use the same physical most-significant-first parser. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation CountBank Gates

theorem field_number (B w : ℕ) (fit:w<2^B):Bounded.value (CircuitEncoding.Code.field B w) 0=w:=by
  rw [Bounded.shifted,Nat.zero_mul,Nat.zero_add]
  have raw:CircuitEncoding.Code.readNumber B (CircuitEncoding.Code.field B w)=some (w,[]):=by
    simpa only [List.append_nil] using CircuitEncoding.Code.read_field B w fit []
  exact ((ShortSyntax.full_width ..).mp raw).2.symm

theorem field_read (B w : ℕ) (rest : Word) (A : Word→Bool) (fit:w<2^B):
    Runs WidthReader.parser (Fields.word (Fields.unary B++(CircuitEncoding.Code.field B w++rest))) A Data.empty
      (WidthReader.data (2*B+1) w 0) (WidthReader.price w B):=by
  let v:=CircuitEncoding.Code.field B w
  have size:v.length=B:=CircuitEncoding.Code.field_length ..
  have first:=WidthReader.opened v rest A
  have next:=WidthReader.loop (Fields.unary v.length) v rest A
  rw [show (Fields.unary v.length).length=v.length+1 by simp [Fields.unary],field_number B w fit] at next
  have full:=run_join first next
  simpa only [WidthReader.parser,WidthReader.price,size,Tagged.pairWord,show B+1+B=2*B+1 by omega] using full

def parser : Piece 13:=(WidthReader.parser.thenDo (.ofCode leftward)).thenDo measureInput
def readFee (s B w : ℕ):=WidthReader.price w B+1+(2*B+1+2)+1+(2*s+1)

theorem dimensions (C : Gates.Circuit w) (A : Word→Bool):let xs:=File.write C;let B:=CircuitEncoding.Code.width w C.gates
    Runs parser (Fields.word xs) A Data.empty (CountBank.start xs.length w) (readFee xs.length B w):=by
  let B:=CircuitEncoding.Code.width w C.gates
  let tail:=CircuitEncoding.Code.field B C.gates++(File.records B C.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output))
  let x:=File.write C
  have fit:w<2^B:=by have h:=CircuitEncoding.Code.room w C.gates;unfold B;omega
  have first:=field_read B w tail A fit
  change Runs WidthReader.parser (Fields.word x) A _ _ _ at first
  let p:=2*B+1
  have bound:p≤(Fields.word x).1:=by
    change 2*B+1≤(Fields.unary B++(CircuitEncoding.Code.field B w++tail)).length
    simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length];omega
  have rewind_:=returned (WidthReader.data p w 0) (Fields.word x) A p rfl bound
  have last:=Suffix.counted [] x A w
  simp only [List.nil_append,List.length_nil] at last
  have state_:({WidthReader.data p w 0 with cursor:=0}:Data 13)=Suffix.boundary 0 0 w 0:=Suffix.decoded_boundary 0 w
  rw [state_] at rewind_
  exact run_join (run_join first rewind_) last

end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.dimensions

