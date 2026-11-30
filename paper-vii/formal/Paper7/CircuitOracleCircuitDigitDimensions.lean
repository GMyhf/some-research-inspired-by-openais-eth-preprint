import Paper7.CircuitOracleCircuitDigitField

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation CountBank Gates

def packet (j : ℕ) (xs : Word):=Fields.natField j++xs
def digitParser:Piece 13:=((skipDigit.thenDo WidthReader.parser).thenDo (.ofCode leftward)).thenDo measureInput
def digitRead (s B w h : ℕ):=h+1+1+WidthReader.price w B+1+(h+(2*B+1)+2)+1+(2*s+1)
theorem digit_dimensions (j : ℕ) (C : Gates.Circuit w) (A : Word→Bool):
    let xs:=packet j (File.write C);let B:=CircuitEncoding.Code.width w C.gates
    Runs digitParser (Fields.word xs) A Data.empty (start xs.length w) (digitRead xs.length B w (Fields.natField j).length):=by
  let l:=Fields.natField j
  let B:=CircuitEncoding.Code.width w C.gates
  let tail:=CircuitEncoding.Code.field B C.gates++(File.records B C.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output))
  let x:=packet j (File.write C)
  have fit:w<2^B:=by have h:=CircuitEncoding.Code.room w C.gates;unfold B;omega
  have skipped_:=skipped j (File.write C) A
  have field_:=field_at l B w tail A fit
  change Runs WidthReader.parser (Fields.word x) A _ _ _ at field_
  have first:=run_join skipped_ field_
  let p:=l.length+(2*B+1)
  have bound:p≤(Fields.word x).1:=by
    change l.length+(2*B+1)≤(l++(Fields.unary B++(CircuitEncoding.Code.field B w++tail))).length
    simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length];omega
  have back:=returned (WidthReader.data p w 0) (Fields.word x) A p rfl bound
  have last:=Suffix.counted [] x A w
  simp only [List.nil_append,List.length_nil] at last
  have st:({WidthReader.data p w 0 with cursor:=0}:Data 13)=Suffix.boundary 0 0 w 0:=Suffix.decoded_boundary 0 w
  rw [st] at back
  exact run_join (run_join first back) last

end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.digit_dimensions
