import Paper7.CircuitOracleCountIndexField
import Paper7.CircuitOracleCountSeed
import Paper7.CircuitOracleGateSize

/-! A fixed finite-control arithmetic kernel renders a runtime-width
pointer. The original value, width, and remaining record count survive
the most-significant-bit-first pass on the physical counter tapes. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open BinaryCounter
abbrev Small := Store Bool 10

def slot (v B left : ℕ) (out : Word) : Small :=
  ⟨fun i=>if i=6 then v else if i=7 then B else if i=8 then left else 0,out⟩

theorem scratch (v B h : ℕ) (out : Word) : stage (slot v B h []) 0 0 0 0 out=slot v B h out := by
  apply Store.extensional
  · intro i;fin_cases i <;> rfl
  · rfl

def fixedField : Stmt Bool 10 := .seq (copyAdd 7 3 5) printDigits
def fieldFee (v B : ℕ) := (7*B+2)+((1+digitFee v B)*B+1)

theorem rendered (v B left : ℕ) (out : Word) (cap : v<2^B) :
    ∃t≤fieldFee v B,Does fixedField (slot v B left out) t
      (slot v B left (out++CircuitEncoding.Code.field B v)) := by
  let s := slot v B left out
  have C := copied s (7:Fin 10) 3 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have start : s.set 3 (s.reg 3+s.reg 7)=stage (slot v B left []) 0 B 0 0 out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,slot,stage,slots,BinaryCounter.frame,Store.set,update]
    · rfl
  rw [start] at C
  obtain ⟨t,limit,R⟩ := emitted_all (slot v B left []) B out
  change t≤(1+digitFee v B)*B+1 at limit
  change Does printDigits _ t (stage (slot v B left []) 0 0 0 0 (out++serial v B)) at R
  rw [scratch,field v B cap] at R
  exact ⟨_,Nat.add_le_add_left limit _,Does.seq C R⟩

def bits (w : ℕ) := CircuitEncoding.Code.width w 1

theorem fits (w : ℕ) : w+3<2^bits w := by
  simpa only [bits,Nat.add_assoc] using CircuitEncoding.Code.room w 1

def measure : Stmt Bool 10 := .seq DynamicHeader.measureAll (.seq (move 3 7) (.emit false))
def measureFee (v : ℕ) := DynamicHeader.measureFee v+(3*Fields.width v+1+1)

theorem measured (v left : ℕ) (out : Word) :
    ∃t≤measureFee v,Does measure (slot v 0 left out) t
      (slot v (Fields.width v) left (out++Fields.unary (Fields.width v))) := by
  let B := Fields.width v
  let ones := out++List.replicate B true
  let s := slot v 0 left []
  let a := stage s 0 B 0 0 ones
  let b := (a.set 3 0).set 7 (a.reg 7+a.reg 3)
  obtain ⟨t,limit,M⟩ := DynamicHeader.width_field s out
  change t≤DynamicHeader.measureFee v at limit
  change Does DynamicHeader.measureAll (stage s 0 0 0 0 out) t a at M
  rw [show stage s 0 0 0 0 out=slot v 0 left out from scratch ..] at M
  have S : Does (move 3 7) a (3*B+1) b := Stmt.moved a (3:Fin 10) 7 (by decide)
  have E : Does (.emit false) b 1 {b with out:=ones++[false]} := Does.emit ..
  have end_ : {b with out:=ones++[false]}=slot v B left (out++Fields.unary B) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,s,slot,stage,slots,BinaryCounter.frame,Store.set,update]
    · simp [slot,ones,Fields.unary,List.append_assoc]
  rw [end_] at E
  exact ⟨_,Nat.add_le_add_right limit _,Does.seq M (Does.seq S E)⟩

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.rendered
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.measured
