import Paper7.CircuitOracleCounterPower

/-! A fixed counted unary-register division by two. Each consumed input
unit traverses one parity state and costs five transitions. The result
and remainder reside on physical register tapes. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def frame (s : Tape) (a b parity : ℕ) : Tape := {s with reg:=fun i=>if i=0 then a else if i=1 then b else if i=2 then parity else s.reg i}

def flip : Stmt Bool 10 := .cond 2 (.seq (.inc 2) .skip) (.seq (.dec 2) (.inc 1))
def unit : Stmt Bool 10 := .seq (.dec 0) flip
def halve : Stmt Bool 10 := .loop 0 unit

theorem flip_even (s : Tape) (v q : ℕ) : Does flip (frame s v q 0) 3 (frame s v q 1) := by
  let a := frame s v q 0
  have I : Does (.inc 2) a 1 (a.set 2 (a.reg 2+1)) := Does.inc .. 
  have eq : a.set 2 (a.reg 2+1)=frame s v q 1 := by
    apply Store.extensional
    · intro j;fin_cases j <;> simp +decide [a,frame,Store.set,update]
    · rfl
  rw [eq] at I
  exact Does.yes rfl (Does.seq I (Does.skip _))

theorem flip_odd (s : Tape) (v q : ℕ) : Does flip (frame s v q 1) 3 (frame s v (q+1) 0) := by
  let a := frame s v q 1
  let b := a.set 2 (a.reg 2-1)
  have D : Does (.dec 2) a 1 b := Does.dec .. 
  have I : Does (.inc 1) b 1 (b.set 1 (b.reg 1+1)) := Does.inc .. 
  have eq : b.set 1 (b.reg 1+1)=frame s v (q+1) 0 := by
    apply Store.extensional
    · intro j;fin_cases j <;> simp +decide [a,b,frame,Store.set,update]
    · rfl
  rw [eq] at I
  exact Does.no (by decide : (1:ℕ)≠0) (Does.seq D I)

theorem progress (s : Tape) (v z : ℕ) :
    Does unit (frame s (v+1) (z/2) (z%2)) 4 (frame s v ((z+1)/2) ((z+1)%2)) := by
  let a := frame s (v+1) (z/2) (z%2)
  have D : Does (.dec 0) a 1 (a.set 0 (a.reg 0-1)) := Does.dec ..
  have eq : a.set 0 (a.reg 0-1)=frame s v (z/2) (z%2) := by
    apply Store.extensional
    · intro j;fin_cases j <;> simp +decide [a,frame,Store.set,update]
    · rfl
  rw [eq] at D
  change Does (.seq (.dec 0) flip) a (1+3) _
  apply Does.seq D
  by_cases parity : z%2=0
  · simpa only [parity,show (z+1)/2=z/2 by omega,show (z+1)%2=1 by omega] using flip_even s v (z/2)
  · have one : z%2=1 := by omega
    simpa only [one,show (z+1)/2=z/2+1 by omega,show (z+1)%2=0 by omega] using flip_odd s v (z/2)

theorem halved (s : Tape) (v : ℕ) :
    Does halve (frame s v 0 0) (5*v+1) (frame s 0 (v/2) (v%2)) := by
  let path := fun j=>frame s j ((v-j)/2) ((v-j)%2)
  have run (j : ℕ) (lt : j<v) : Does unit (path (j+1)) 4 (path j) := by
    dsimp only [path]
    have eq : v-(j+1)+1=v-j := by omega
    simpa only [eq] using progress s j (v-(j+1))
  simpa [halve,path] using countdown (0:Fin 10) unit path v 4 (fun _ _=>rfl) run

def replaceHalf : Stmt Bool 10 := .seq halve (move 1 0)
theorem replaced (s : Tape) (v : ℕ) :
    Does replaceHalf (frame s v 0 0) (5*v+1+(3*(v/2)+1)) (frame s (v/2) 0 (v%2)) := by
  let a := frame s 0 (v/2) (v%2)
  have M := Stmt.moved a (1:Fin 10) 0 (by decide)
  have eq : (a.set 1 0).set 0 (a.reg 0+a.reg 1)=frame s (v/2) 0 (v%2) := by
    apply Store.extensional
    · intro j;fin_cases j <;> simp +decide [a,frame,Store.set,update]
    · rfl
  rw [eq] at M
  exact Does.seq (halved s v) M

end Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.replaced
