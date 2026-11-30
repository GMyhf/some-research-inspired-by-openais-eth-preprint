import Paper7.CircuitOracleCounterPower
import Paper7.CircuitOracleCounterExponential

/-! The fixed decision-machine clock is computed from the measured input
length, and the exponential padding is computed from the measured
payload length. Both pieces physically emit their complete zero suffix. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Padding
open WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def plain (b m : ℕ) (w : Word) : Tape := ⟨fun i => if i=0 then b else if i=1 then m else 0,w⟩
def initCode (c : ℕ) : Stmt Bool 10 := .seq (PowerCounter.increments 0 2)
  (.seq (PowerCounter.increments 1 c) (.inc 6))
def timed (k : ℕ) : Stmt Bool 10 := .seq (PowerCounter.raised k) (emitUnary 6 false)
def growthCode : Stmt Bool 10 := .seq SquareCounter.code (.seq (.inc 6) ExpCounter.code)

theorem initialized (n c : ℕ) (w : Word) :
    Does (initCode c) (plain n n w) (c+5)
      (PowerCounter.frame (plain (n+2) (n+c) w) (n+2) 1 0) := by
  let s := plain n n w
  let a := s.set 0 (s.reg 0+2)
  let b := a.set 1 (a.reg 1+c)
  have A : Does (PowerCounter.increments 0 2) s 3 a := PowerCounter.incremented .. 
  have B : Does (PowerCounter.increments 1 c) a (c+1) b := PowerCounter.incremented .. 
  have C : Does (.inc 6) b 1 (b.set 6 (b.reg 6+1)) := Does.inc .. 
  have out : b.set 6 (b.reg 6+1)=PowerCounter.frame (plain (n+2) (n+c) w) (n+2) 1 0 := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [a,b,s,plain,PowerCounter.frame,Store.set,update]
    · rfl
  simpa only [initCode,out,show 3+(c+1+1)=c+5 by omega] using Does.seq A (Does.seq B C)

def clockCost (n k : ℕ) := PowerCounter.clock (n+2) k+(3*(n+2)^k+1)

theorem printed_clock (n m k : ℕ) (w : Word) :
    Does (timed k) (PowerCounter.frame (plain (n+2) m w) (n+2) 1 0) (clockCost n k)
      (plain (n+2) m (w++List.replicate ((n+2)^k) false)) := by
  let s := plain (n+2) m w
  let v := (n+2)^k
  let t := PowerCounter.frame s (n+2) v 0
  have P := PowerCounter.powered s (n+2) k
  have W := emitted t (6:Fin 10) false
  have out : ({t.set 6 0 with out:=t.out++List.replicate (t.reg 6) false}:Tape)=
      plain (n+2) m (w++List.replicate v false) := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [t,s,PowerCounter.frame,plain,Store.set,update]
    · rfl
  have total := Does.seq P W
  rw [out] at total
  exact total

def growthCost (m : ℕ) := let e := Fields.root 1 m
  (14*m+8)*m+1+1+((10*2^e+5)*e+2+3*2^e)

theorem printed_growth (b m : ℕ) (w : Word) :
    ∃t≤growthCost m,∃v,Does growthCode (plain b m w) t v ∧ v.out=w++List.replicate (2^(Fields.root 1 m)) false := by
  let s := plain b m w
  let e := Fields.root 1 m
  let h := SquareCounter.frame s 0 e (SquareCounter.track m).2
  have first : SquareCounter.frame s m 0 0=s := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [s,SquareCounter.frame,plain]
    · rfl
  obtain ⟨u,ub,rt⟩ := SquareCounter.counted s m
  rw [first] at rt
  have I : Does (.inc 6) h 1 (h.set 6 (h.reg 6+1)) := Does.inc .. 
  have placed : h.set 6 (h.reg 6+1)=ExpCounter.frame h e 1 := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [h,s,SquareCounter.frame,ExpCounter.frame,Store.set,update,plain]
    · rfl
  rw [placed] at I
  obtain ⟨l,lb,write⟩ := ExpCounter.written h e
  refine ⟨u+(1+l),?_,_,Does.seq rt (Does.seq I write),rfl⟩
  change u+(1+l)≤(14*m+8)*m+1+1+((10*2^e+5)*e+2+3*2^e)
  omega

def code (c k : ℕ) := (initCode c).seq ((timed k).seq growthCode)
def time (n c k : ℕ) := c+5+clockCost n k+growthCost (n+c)

theorem full (n c k : ℕ) (w : Word) :
    ∃t≤time n c k,∃v,Does (code c k) (plain n n w) t v ∧
      v.out=w++List.replicate ((n+2)^k+2^(Fields.root 1 (n+c))) false := by
  have init := initialized n c w
  have clocked := printed_clock n (n+c) k w
  obtain ⟨t,ub,u,grown,correct⟩ := printed_growth (n+2) (n+c) (w++List.replicate ((n+2)^k) false)
  refine ⟨(c+5)+(clockCost n k+t),by unfold time;omega,u,Does.seq init (Does.seq clocked grown),?_⟩
  rw [correct,List.replicate_add,List.append_assoc]

end Paper7.CircuitLanguages.Relativized.Counter.Padding
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Padding.full
