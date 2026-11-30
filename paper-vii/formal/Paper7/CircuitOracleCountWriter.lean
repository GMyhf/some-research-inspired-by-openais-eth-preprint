import Paper7.CircuitOracleCountPayload
import Paper7.CircuitOracleCountCopy
import Paper7.CircuitOracleSquareMachine

/-! One fixed program produces the entire canonical address from the
original annotated input and the current loop register. At completion
the source head and all scratch heads are again at their origins. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def label (m : Payload.Program) := true::Fields.natField (Encodable.encode m)
def request (m : Payload.Program) (x : Word) (j : ℕ) := (Payload.request m (some j) x).word

theorem request_word (m : Payload.Program) (x : Word) (j : ℕ) :
    request m x j=label m++(Fields.natField j++x) := rfl

theorem label_size (m : Payload.Program) (x : Word) (j : ℕ) :
    (request m x j).length=payloadLen x.length (label m).length (Fields.width j) := by
  rw [request_word];simp [payloadLen,Fields.field_size];omega

theorem header_value (m : Payload.Program) (x : Word) (j : ℕ) :
    beforeInput (label m) x.length j++x=true::Relativized.header (request m x j) := by
  let l := label m
  let B := Fields.width j
  have eq : (request m x j).length=l.length+(x.length+(2*B+1)) := by
    rw [label_size];dsimp only [payloadLen,l,B];omega
  rw [Relativized.header,Fields.unary,eq,List.replicate_add l.length (x.length+(2*B+1)) true,List.replicate_add x.length (2*B+1) true]
  simp only [beforeInput,opening,leading,l,B,request_word,List.cons_append,List.append_assoc,List.nil_append]

def writer (m : Payload.Program) := ((Piece.arith (header (label m))).thenDo (transfer some)).thenDo
  (.arith (close (label m).length m.2.2.2))

def time (m : Payload.Program) (n j : ℕ) := let a := (label m).length
  (leadFee a n j+DynamicHeader.price j a)+1+(2*n+1)+1+closeFee n j a m.2.2.2

theorem full (m : Payload.Program) (x : ReductionLanguages.Input) (j : ℕ) (A : Word→Bool) :
    let q := CountDigits.address SquareMachine.growth m (sourceWord x) j
    Runs (writer m) x A (start x.1 j) {(start x.1 j) with word:=q} (time m x.1 j) := by
  let n := x.1
  let l := label m
  let B := Fields.width j
  let z := request m (sourceWord x) j
  let before := beforeInput l n j
  let s := temp j B before
  have len : (sourceWord x).length=n := by simp [sourceWord,n]
  obtain ⟨h,hb,header_⟩ := header_done l n j
  have H := run_more (run_arith x A (0:ℤ) header_) hb
  have body := copy_run x A (bank n j 0 s).reg before (show (bank n j 0 s).reg 12=0 from rfl) some
  rw [List.filterMap_some] at body
  obtain ⟨v,vb,last⟩ := closed n j l.length m.2.2.2 (before++sourceWord x)
  have end_ := run_more (run_arith x A (0:ℤ) last) vb
  have path := run_join (run_join H body) end_
  have word : before++sourceWord x=true::Relativized.header z := by
    simpa only [len,before,l,z] using header_value m (sourceWord x) j
  have length : z.length=payloadLen n l.length B := by simpa only [len] using label_size m (sourceWord x) j
  have clock_ : Payload.work z=(n+2)^m.2.2.2 := by
    change Payload.work (Payload.request m (some j) (sourceWord x)).word=_
    rw [Payload.work,Payload.loaded]
    simp [Payload.request,Payload.clock,n,sourceWord]
  have printed : (before++sourceWord x)++List.replicate ((n+2)^m.2.2.2+2^(Fields.root 1 (payloadLen n l.length B))) false=
      CountDigits.address SquareMachine.growth m (sourceWord x) j := by
    change _=true::(Relativized.header z++List.replicate (Payload.pad SquareMachine.growth z-(2*z.length+2)) false)
    rw [word,Payload.pad,clock_,←length,SquareMachine.growth]
    have neg (a b c : ℕ) : a+b+c-a=b+c := by omega
    rw [neg];rfl
  exact printed ▸ path

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.full
