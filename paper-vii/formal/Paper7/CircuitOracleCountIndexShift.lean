import Paper7.CircuitOracleCountWidth

/-! Physically select a varying bit from a varying integer index.
The stored original value survives. Every bit position counts its own
shifts and clears all temporary unary register tapes. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def shiftOne : Stmt Bool 10 := .seq (.dec 4) dropLow
def shiftAll : Stmt Bool 10 := .loop 4 shiftOne

theorem shifting (s : Tape) (v w j : ℕ) (out : Word) :
    Does shiftOne (stage s v w (j+1) 0 out) (1+divFee v) (stage s (v/2) w j 0 out) := by
  let a := stage s v w (j+1) 0 out
  have D : Does (.dec 4) a 1 (a.set 4 (a.reg 4-1)) := Does.dec ..
  have eq : a.set 4 (a.reg 4-1)=stage s v w j 0 out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,stage,slots,frame,Store.set,update]
    · rfl
  rw [eq] at D
  exact Does.seq D (dropped ..)

theorem shifted (s : Tape) (v w j : ℕ) (out : Word) :
    ∃t≤(8*v+8)*j+1, Does shiftAll (stage s v w j 0 out) t (stage s (v/2^j) w 0 0 out) := by
  induction j generalizing v with
  | zero =>
    exact ⟨1,by simp,by simpa [shiftAll] using (Does.stop (i:=(4:Fin 10)) (a:=shiftOne) (s:=stage s v w 0 0 out) rfl)⟩
  | succ j ih =>
    obtain ⟨t,le,path⟩ := ih (v/2)
    have rep : v/2/2^j=v/2^(j+1) := by rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
    have mono := Nat.mul_le_mul_right j (show 8*(v/2)+8≤8*v+8 by omega)
    have fee := divFee_le v
    refine ⟨1+(1+divFee v)+t,by rw [Nat.mul_succ];omega,?_⟩
    rw [←rep]
    exact Does.again (show (stage s v w (j+1) 0 out).reg 4≠0 by exact Nat.succ_ne_zero j) (shifting ..) path

def capture : Stmt Bool 10 := .cond 2 (.emit false) (.emit true)
def collect : Stmt Bool 10 := .seq replaceHalf (.seq capture (.seq (clear 0) (clear 2)))

theorem collected (s : Tape) (v w : ℕ) (out : Word) :
    ∃t≤10*v+10,Does collect (stage s v w 0 0 out) t (stage s 0 w 0 0 (out++[v.testBit 0])) := by
  let q := v/2
  let b := v%2
  let a := stage s q w 0 b out
  have cap : Does capture a 2 {a with out:=out++[v.testBit 0]} := by
    have bit : v.testBit 0=decide (b=1) := by simp [Nat.testBit_eq_decide_div_mod_eq,b]
    by_cases zero : b=0
    · have z : a.reg 2=0 := zero
      have low : decide (b=1)=false := by simp [zero]
      rw [bit,low]
      exact Does.yes z (Does.emit ..)
    · have z : a.reg 2≠0 := zero
      have hi : b=1 := by dsimp [b] at *;omega
      rw [bit,show decide (b=1)=true from decide_eq_true hi]
      exact Does.no z (Does.emit ..)
  let f : Tape := {a with out:=out++[v.testBit 0]}
  have V := cleared f (0:Fin 10)
  have B := cleared (f.set 0 0) (2:Fin 10)
  have last : (f.set 0 0).set 2 0=stage s 0 w 0 0 (out++[v.testBit 0]) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [f,a,stage,slots,frame,Store.set,update]
    · rfl
  rw [last] at B
  have path := Does.seq (replaced (slots s w 0 out) v) (Does.seq cap (Does.seq V B))
  refine ⟨_,?_,path⟩
  change (5*v+1+(3*(v/2)+1))+(2+((2*q+1)+(2*b+1)))≤10*v+10
  dsimp [q,b];omega

end Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.shifted
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.collected
