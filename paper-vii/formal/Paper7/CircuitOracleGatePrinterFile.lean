import Paper7.CircuitOracleGatePrinterPorts
import Paper7.CircuitOracleGatePrinterPointers
import Paper7.CircuitOracleGatePrinterCopy

/-! From the measured input length and requested witness width, one
fixed program serializes the original general-circuit parser's file
for the single oracle gate, including its full ordered input list. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def lead : Stmt Bool 13 := .seq beginFile (.seq (lift heading) firstPorts)
def leadTime (n w : ℕ) := initialFee w+(headingFee w (bits w)+portFee n w)
def wireTime (w : ℕ) := ((fieldFee w (bits w)+4)*w+1)+fieldFee w (bits w)
def code : Piece 13 := ((Piece.arith lead).thenDo (.ofCode (scanConstants 13))).thenDo (.arith (lift allWires))
def fee (n w : ℕ) := (leadTime n w+1+2*n)+1+wireTime w

theorem lead_done (n w : ℕ) :
    ∃t≤leadTime n w,Does lead (bank n w 0 (empty [])) t
      (bank n w 0 (slot 0 (bits w) w (opening w (bits w)++portPrefix n w))) := by
  obtain ⟨v,le,header⟩ := heading_done w w []
  rw [List.nil_append] at header
  have combined := Does.seq (initialized n w []) (Does.seq (placed header n w 0) (ports n w (bits w) (opening w (bits w))))
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_right le _) _,combined⟩

theorem printed (x : ReductionLanguages.Input) (A : Word→Bool) (w : ℕ) :
    ∃d : Data 13,Runs code x A (start x.1 w) d (fee x.1 w) ∧ d.word=Gates.File.write (Gates.one (sourceWord x) w) := by
  let n := x.1
  let B := bits w
  let l := opening w B++portPrefix n w
  let m := l++(sourceWord x).flatMap constant
  let s := bank n w 0 (slot 0 B w l)
  obtain ⟨t,le,P⟩ := lead_done n w
  have C := copy_run x A s.reg l
  obtain ⟨u,lu,W⟩ := finished w B m (by have h:=fits w;change w<2^bits w;omega)
  have path := run_join (run_join (run_arith x A 0 P) C) (run_arith x A (n:ℤ) (placed W n w 0))
  refine ⟨_,run_more path ?_,?_⟩
  · change (t+1+2*n)+1+u≤fee n w
    unfold fee wireTime
    change u≤(fieldFee w (bits w)+4)*w+1+fieldFee w (bits w) at lu
    omega
  · rw [original]
    change m++(pointers B 0 w++CircuitEncoding.Code.field B w)=bytes (sourceWord x) w B
    have size : (sourceWord x).length=n := by simp [sourceWord,n]
    simp only [bytes,size,m,l,List.append_assoc]

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.printed
