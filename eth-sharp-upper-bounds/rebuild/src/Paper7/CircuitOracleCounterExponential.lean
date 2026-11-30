import Paper7.CircuitOracleCounterRoot

/-! The physical output padding is obtained by repeated unary doubling.
The outer register counts down the computed integral exponent. The last
loop writes each zero into its own fresh query-tape cell. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ExpCounter
open WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def frame (s : Tape) (e v : ℕ) : Tape := {s with reg:=fun i =>
  if i=2 then e else if i=6 then v else if i=7 then 0 else if i=8 then 0 else s.reg i}

def twice : Stmt Bool 10 := .seq (copyAdd 6 7 8) (move 7 6)
def body : Stmt Bool 10 := .seq (.dec 2) twice
def code : Stmt Bool 10 := .seq (.loop 2 body) (emitUnary 6 false)

theorem doubling (s : Tape) (e v : ℕ) :
    Does body (frame s (e+1) v) (10*v+4) (frame s e (v*2)) := by
  let t := frame s (e+1) v
  let a := t.set 2 (t.reg 2-1)
  let b := a.set 7 (a.reg 7+a.reg 6)
  have D : Does (.dec 2) t 1 a := Does.dec .. 
  have C : Does (copyAdd 6 7 8) a (7*a.reg 6+2) b := copied _ _ _ _ (by decide) (by decide) (by decide) rfl
  have M := Stmt.moved b (7:Fin 10) 6 (by decide)
  have end_ : (b.set 7 0).set 6 (b.reg 6+b.reg 7)=frame s e (v*2) := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [a,b,t,frame,Store.set,update,Nat.mul_two]
    · rfl
  have le : 1+(7*a.reg 6+2+(3*b.reg 7+1))=10*v+4 := by
    change 1+(7*v+2+(3*(0+v)+1))=10*v+4
    omega
  simpa only [body,twice,end_,le] using Does.seq D (Does.seq C M)

theorem written (s : Tape) (e : ℕ) :
    ∃t≤(10*2^e+5)*e+2+3*2^e,Does code (frame s e 1) t
      {frame s 0 0 with out:=s.out++List.replicate (2^e) false} := by
  let path := fun j => frame s j (2^(e-j))
  have step (j : ℕ) (less : j<e) : ∃t≤10*2^e+4,Does body (path (j+1)) t (path j) := by
    have pow : (2:ℕ)^(e-(j+1))≤2^e := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    refine ⟨_,by have h:=Nat.mul_le_mul_left 10 pow;exact Nat.add_le_add_right h 4,?_⟩
    dsimp only [path]
    rw [show e-j=(e-(j+1))+1 by omega,Nat.pow_succ]
    exact doubling .. 
  obtain ⟨n,limit,h⟩ := bounded_countdown (2:Fin 10) body path e (10*2^e+4) (fun _ _ => rfl) step
  have L : Does (.loop 2 body) (frame s e 1) n (frame s 0 (2^e)) := by simpa [path] using h
  have B := emitted (frame s 0 (2^e)) (6:Fin 10) false
  have en : (frame s 0 (2^e)).set 6 0=frame s 0 0 := by
    apply Store.extensional
    · intro i
      fin_cases i <;> simp +decide [frame,Store.set,update]
    · rfl
  have cost : n+(3*(2^e)+1)≤(10*2^e+5)*e+2+3*2^e := by
    rw [show 1+(10*2^e+4)=10*2^e+5 by omega] at limit
    omega
  refine ⟨_,cost,?_⟩
  simpa only [code,en,show (frame s 0 (2^e)).reg 6=2^e by rfl,show (frame s 0 (2^e)).out=s.out by rfl] using Does.seq L B

end Paper7.CircuitLanguages.Relativized.Counter.ExpCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExpCounter.written
