import Paper7.CircuitOracleCountIndexShift
import Paper7.FinitePrecisionUniversalBits

/-! Print the canonical binary body of a variable digit address.
Columns are visited from the most significant to the least significant,
using the retained original numeral and an actual shifted unary copy. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def setup : Stmt Bool 10 := .seq (.dec 3) (.seq (copyAdd 6 0 5) (copyAdd 3 4 5))

theorem setup_run (s : Tape) (w : ℕ) (out : Word) :
    Does setup (stage s 0 (w+1) 0 0 out) (1+((7*s.reg 6+2)+(7*w+2))) (stage s (s.reg 6) w w 0 out) := by
  let a := stage s 0 (w+1) 0 0 out
  let b := a.set 3 (a.reg 3-1)
  let e := b.set 0 (b.reg 0+b.reg 6)
  have D : Does (.dec 3) a 1 b := Does.dec ..
  have C := copied b (6:Fin 10) 0 5 (by decide) (by decide) (by decide) (show b.reg 5=0 from rfl)
  have R := copied e (3:Fin 10) 4 5 (by decide) (by decide) (by decide) (show e.reg 5=0 from rfl)
  have finish : e.set 4 (e.reg 4+e.reg 3)=stage s (s.reg 6) w w 0 out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,e,stage,slots,frame,Store.set,update]
    · rfl
  rw [finish] at R
  exact Does.seq D (Does.seq C R)

def digit : Stmt Bool 10 := .seq setup (.seq shiftAll collect)
def printDigits : Stmt Bool 10 := .loop 3 digit
def digitFee (n w : ℕ) := 1+((7*n+2)+(7*w+2))+((8*n+8)*w+1+(10*n+10))

theorem digit_run (s : Tape) (w : ℕ) (out : Word) :
    ∃t≤digitFee (s.reg 6) w,Does digit (stage s 0 (w+1) 0 0 out) t
      (stage s 0 w 0 0 (out++[(s.reg 6).testBit w])) := by
  let n := s.reg 6
  obtain ⟨u,h,P⟩ := shifted s n w w out
  obtain ⟨t,ht,C⟩ := collected s (n/2^w) w out
  have eq : (n/2^w).testBit 0=n.testBit w := by rw [Nat.testBit_div_two_pow,Nat.zero_add]
  rw [eq] at C
  have le : n/2^w≤n := Nat.div_le_self _ _
  refine ⟨_,?_,Does.seq (setup_run s w out) (Does.seq P C)⟩
  change 1+((7*n+2)+(7*w+2))+(u+t)≤digitFee n w
  unfold digitFee;omega

def serial (n : ℕ) : ℕ→Word
  | 0=>[]
  | w+1=>n.testBit w::serial n w

theorem emitted_all (s : Tape) (w : ℕ) (out : Word) :
    ∃t≤(1+digitFee (s.reg 6) w)*w+1,Does printDigits (stage s 0 w 0 0 out) t
      (stage s 0 0 0 0 (out++serial (s.reg 6) w)) := by
  induction w generalizing out with
  | zero => exact ⟨1,by simp,by simpa [serial,printDigits] using (Does.stop (i:=(3:Fin 10)) (a:=digit) (s:=stage s 0 0 0 0 out) rfl)⟩
  | succ w ih =>
    obtain ⟨t,lt,one⟩ := digit_run s w out
    obtain ⟨u,lu,tail⟩ := ih (out++[(s.reg 6).testBit w])
    have mono : digitFee (s.reg 6) w≤digitFee (s.reg 6) (w+1) := by unfold digitFee;gcongr <;> omega
    have growing := Nat.mul_le_mul_right w (Nat.add_le_add_left mono 1)
    have run := Does.again (show (stage s 0 (w+1) 0 0 out).reg 3≠0 from Nat.succ_ne_zero _) one tail
    exact ⟨1+t+u,by rw [Nat.mul_succ];omega,by simpa [serial,printDigits,List.append_assoc] using run⟩

theorem serial_eq (n w : ℕ) : serial n w=List.ofFn (fun i : Fin w=>n.testBit (w-1-i.val)) := by
  induction w with
  | zero=>simp [serial]
  | succ w ih=>
    rw [List.ofFn_succ]
    simp only [serial,Fin.val_zero,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Fin.val_succ,List.cons.injEq,true_and]
    rw [ih]
    congr 1
    funext i
    congr 1
    omega

theorem field (n w : ℕ) (cap : n<2^w) : serial n w=CircuitEncoding.Code.field w n := by
  rw [serial_eq,CircuitEncoding.Code.field]
  congr 1
  funext i
  exact (UniversalGenerator.digits_bit w n cap i).symm

end Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.emitted_all
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.field
