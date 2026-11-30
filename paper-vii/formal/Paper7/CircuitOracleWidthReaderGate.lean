import Paper7.CircuitOracleWidthReaderMeasure
import Paper7.CircuitOracleWidthMachine

/-! The actual compound medium is parsed, its retained source row is
measured and rewound, and the general gate-file bytes are emitted in
order on the physical output tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Suffix
open CountBank GatePrinter Preparation

theorem gate (l x : Word) (A : Word→Bool) (w : ℕ) :
    ∃d : Data 13,Runs GatePrinter.code (Fields.word (l++x)) A (boundary l.length x.length w 0) d (fee x.length w) ∧
      d.word=Gates.File.write (Gates.one x w) := by
  let n:=x.length
  let B:=bits w
  let h:=GatePrinter.opening w B++portPrefix n w
  let m:=h++x.flatMap constant
  let s:=bank n w 0 (slot 0 B w h)
  obtain ⟨t,le,P⟩:=lead_done n w
  have C:=scan_constants l x A s.reg h
  obtain ⟨u,lu,W⟩:=finished w B m (by have hh:=fits w;change w<2^bits w;omega)
  have path:=run_join (run_join (run_arith (Fields.word (l++x)) A (l.length:ℤ) P) C)
    (run_arith (Fields.word (l++x)) A ((l.length:ℤ)+n) (placed W n w 0))
  refine ⟨_,run_more path ?_,?_⟩
  · change (t+1+2*n)+1+u≤fee n w
    unfold fee wireTime
    change u≤(fieldFee w (bits w)+4)*w+1+fieldFee w (bits w) at lu
    omega
  · rw [original]
    change m++(pointers B 0 w++CircuitEncoding.Code.field B w)=bytes x w B
    simp only [bytes,m,h,n,List.append_assoc]

def file : Piece 13 := (WidthReader.parser.thenDo measureInput).thenDo GatePrinter.code
def charge (n w : ℕ) := (WidthReader.price w (Fields.width w)+1+(2*n+1))+1+fee n w

theorem emitted (x : Word) (w : ℕ) (A : Word→Bool) : let v:=BinaryLength.digits w
    ∃d : Data 13,Runs file (Fields.word (Tagged.pairWord v x)) A Data.empty d (charge x.length w) ∧
      d.word=Gates.File.write (Gates.one x w) := by
  let v:=BinaryLength.digits w
  let l:=Fields.unary v.length++v
  have media : Tagged.pairWord v x=l++x := by simp only [Tagged.pairWord,l,List.append_assoc]
  have len : l.length=2*v.length+1 := by simp [l,Fields.unary];omega
  have digits : v.length=Fields.width w := CircuitEncoding.Code.field_length ..
  have D:=WidthReader.computed w x A
  change Runs WidthReader.parser (Fields.word (Tagged.pairWord v x)) A Data.empty (WidthReader.data (2*v.length+1) w 0)
    (WidthReader.price w v.length) at D
  rw [media,←len,decoded_boundary,digits] at D
  obtain ⟨d,G,bytes⟩:=gate l x A w
  exact ⟨d,media ▸ run_join (run_join D (counted l x A w)) G,bytes⟩

end Paper7.CircuitLanguages.Relativized.Counter.Suffix
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Suffix.emitted
