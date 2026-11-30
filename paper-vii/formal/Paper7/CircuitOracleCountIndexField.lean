import Paper7.CircuitOracleCountIndexDigits
import Paper7.CircuitOracleCounterMacros

/-! The genuine prefix-free binary encoding of a varying count-bit
index, including zero. Its program is independent of the index, and
its charged clock is polynomial in the index's unary register value. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def loadNumber : Stmt Bool 10 := copyAdd 6 0 5

theorem fetched (s : Tape) (out : Word) : Does loadNumber (stage s 0 0 0 0 out) (7*s.reg 6+2) (stage s (s.reg 6) 0 0 0 out) := by
  let a := stage s 0 0 0 0 out
  have C := copied a (6:Fin 10) 0 5 (by decide) (by decide) (by decide) (show a.reg 5=0 from rfl)
  have eq : a.set 0 (a.reg 0+a.reg 6)=stage s (s.reg 6) 0 0 0 out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,stage,slots,frame,Store.set,update]
    · rfl
  rw [eq] at C;exact C

def body : Stmt Bool 10 := .seq loadNumber (.seq measure (.seq (.emit false) printDigits))
def numeral : Stmt Bool 10 := .cond 6 (literal (Fields.natField 0)) body
def fee (n : ℕ) := 1+((7*n+2)+((8*n+9)*n+1+(1+((1+digitFee n (n+1))*(n+1)+1))))

theorem natural (s : Tape) (out : Word) :
    ∃t≤fee (s.reg 6),Does numeral (stage s 0 0 0 0 out) t (stage s 0 0 0 0 (out++Fields.natField (s.reg 6))) := by
  let n := s.reg 6
  by_cases zero : n=0
  · have h := print_literal (Fields.natField 0) (stage s 0 0 0 0 out)
    have eq : s.reg 6=0 := zero
    rw [eq]
    refine ⟨_,?_,Does.yes (show (stage s 0 0 0 0 out).reg 6=0 from zero) h⟩
    decide
  · let w := Fields.width n
    have len : width n=w := if_neg zero
    obtain ⟨t,tt,meas⟩ := measured s n 0 0 out
    rw [len,Nat.zero_add] at meas
    let head := out++List.replicate w true
    have delimiter : Does (.emit false) (stage s 0 w 0 0 head) 1 (stage s 0 w 0 0 (head++[false])) := Does.emit ..
    obtain ⟨u,uu,digits⟩ := emitted_all s w (head++[false])
    have N : s.reg 6=n := rfl
    rw [N] at uu
    rw [N,field _ _ (Fields.width_pos n)] at digits
    have bytes : (head++[false])++CircuitEncoding.Code.field w n=out++Fields.natField n := by simp [head,w,Fields.natField,Fields.unary,List.append_assoc]
    rw [bytes] at digits
    have path := Does.no (i:=(6:Fin 10)) (a:=literal (Fields.natField 0))
      (show (stage s 0 0 0 0 out).reg 6≠0 from zero) (Does.seq (fetched s out) (Does.seq meas (Does.seq delimiter digits)))
    have small : w≤n+1 := Nat.add_le_add_right (Nat.log2_le_self n) 1
    have mono : digitFee n w≤digitFee n (n+1) := by unfold digitFee;gcongr
    have mx := Nat.mul_le_mul (Nat.add_le_add_left mono 1) small
    refine ⟨_,?_,path⟩
    change 1+(7*n+2+(t+(1+u)))≤fee n
    unfold fee;omega

end Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.natural
