import Paper7.CircuitOracleCounterAssembly

/-! Fixed-power clocks are computed by repeated counted multiplication.
Both the nested copy loops and the final move-back are charged on their
actual unary register contents. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.PowerCounter
open WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def frame (s : Tape) (b v a : ℕ) : Tape := {s with reg:=fun i =>
  if i=0 then b else if i=6 then v else if i=7 then a else if i=8 then 0 else s.reg i}

def body : Stmt Bool 10 := .seq (.dec 6) (copyAdd 0 7 8)
def multiply : Stmt Bool 10 := .seq (.loop 6 body) (move 7 6)

theorem mul_step (s : Tape) (b j a : ℕ) :
    Does body (frame s b (j+1) a) (7*b+3) (frame s b j (a+b)) := by
  let t := frame s b (j+1) a
  let u := t.set 6 (t.reg 6-1)
  have D : Does (.dec 6) t 1 u := Does.dec .. 
  have C := copied u (0:Fin 10) 7 8 (by decide) (by decide) (by decide)
    (show u.reg 8=0 by rfl)
  have last : u.set 7 (u.reg 7+u.reg 0)=frame s b j (a+b) := by
    apply Store.extensional
    · intro z
      fin_cases z <;> simp +decide [u,t,frame,Store.set,update]
    · rfl
  simpa only [body,last,show 1+(7*u.reg 0+2)=7*b+3 by change 1+(7*b+2)=7*b+3;omega] using Does.seq D C

def charge (b v : ℕ) := (7*b+4)*v+1+(3*(v*b)+1)

theorem multiplied (s : Tape) (b v : ℕ) :
    Does multiply (frame s b v 0) (charge b v) (frame s b (v*b) 0) := by
  let trace := fun j => frame s b j ((v-j)*b)
  have advance (j : ℕ) (low : j<v) : Does body (trace (j+1)) (7*b+3) (trace j) := by
    dsimp only [trace]
    rw [show (v-j)*b=(v-(j+1))*b+b by rw [show v-j=(v-(j+1))+1 by omega,Nat.add_mul,Nat.one_mul]] 
    exact mul_step .. 
  have looped := countdown (6:Fin 10) body trace v (7*b+3) (fun _ _ => rfl) advance
  have L : Does (.loop 6 body) (frame s b v 0) ((7*b+4)*v+1) (frame s b 0 (v*b)) := by
    simpa [trace,show 1+(7*b+3)=7*b+4 by omega] using looped
  let t := frame s b 0 (v*b)
  have M := Stmt.moved t (7:Fin 10) 6 (by decide)
  have last : (t.set 7 0).set 6 (t.reg 6+t.reg 7)=frame s b (v*b) 0 := by
    apply Store.extensional
    · intro z
      fin_cases z <;> simp +decide [t,frame,Store.set,update]
    · rfl
  exact last ▸ Does.seq L M

def raised : ℕ→Stmt Bool 10
  | 0 => .skip
  | k+1 => .seq (raised k) multiply

def clock : ℕ→ℕ→ℕ
  | _,0 => 1
  | b,k+1 => clock b k+charge b (b^k)

theorem powered (s : Tape) (b k : ℕ) :
    Does (raised k) (frame s b 1 0) (clock b k) (frame s b (b^k) 0) := by
  induction k with
  | zero => exact Does.skip _
  | succ k ih => exact Does.seq ih (multiplied s b (b^k))

theorem clock_bound (b k : ℕ) (pos : 0<b) : clock b k≤(k+1)*(10*b+6)*b^k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have mono := Nat.pow_le_pow_right pos (Nat.le_succ k)
    have one : 1≤b^k := Nat.one_le_pow _ _ pos
    have term : charge b (b^k)≤(10*b+6)*b^k := by unfold charge;nlinarith
    calc
      clock b (k+1) ≤ (k+1)*(10*b+6)*b^k+(10*b+6)*b^k := Nat.add_le_add ih term
      _ = (k+2)*(10*b+6)*b^k := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ mono

def increments (i : Fin 10) : ℕ→Stmt Bool 10
  | 0 => .skip
  | n+1 => .seq (increments i n) (.inc i)

theorem incremented (s : Tape) (i : Fin 10) (n : ℕ) :
    Does (increments i n) s (n+1) (s.set i (s.reg i+n)) := by
  induction n with
  | zero => simpa [increments,set_self] using Does.skip s
  | succ n ih =>
    have D : Does (.inc i) (s.set i (s.reg i+n)) 1 ((s.set i (s.reg i+n)).set i ((s.set i (s.reg i+n)).reg i+1)) := Does.inc _ _
    have h := Does.seq ih D
    have end_ : (s.set i (s.reg i+n)).set i ((s.set i (s.reg i+n)).reg i+1)=s.set i (s.reg i+(n+1)) := by
      apply Store.extensional
      · intro j
        by_cases eq : j=i <;> simp [eq,Store.set,update,Nat.add_assoc]
      · rfl
    simpa only [increments,end_] using h

end Paper7.CircuitLanguages.Relativized.Counter.PowerCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.PowerCounter.powered
#print axioms Paper7.CircuitLanguages.Relativized.Counter.PowerCounter.clock_bound
