import Paper7.CircuitOracleCounterExponential
import Paper7.CircuitLanguagePaddingPrinter

/-! Multiply an actual unary counter by two exactly e times, then
deduct the already written protocol header before emitting its suffix. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
open Preparation WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape:=Store Bool 10
def doubling:Stmt Bool 10:=.loop 2 ExpCounter.body
def doubleFee (e v : ℕ):=(1+(10*(v*2^e)+4))*e+1

theorem multiplied (s : Tape) (e v : ℕ):∃t≤doubleFee e v,
    Does doubling (ExpCounter.frame s e v) t (ExpCounter.frame s 0 (v*2^e)):=by
  let path:=fun j=>ExpCounter.frame s j (v*2^(e-j))
  have step (j : ℕ) (less:j<e):∃t≤10*(v*2^e)+4,Does ExpCounter.body (path (j+1)) t (path j):=by
    have bound:=Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le e (j+1)))
    refine ⟨_,Nat.add_le_add_right (Nat.mul_le_mul_left 10 bound) 4,?_⟩
    unfold path
    rw [show e-j=(e-(j+1))+1 by omega,Nat.pow_succ]
    simpa only [Nat.mul_assoc] using ExpCounter.doubling s j (v*2^(e-(j+1)))
  obtain ⟨t,ht,path_⟩:=bounded_countdown (2:Fin 10) ExpCounter.body path e (10*(v*2^e)+4) (fun _ _=>rfl) step
  exact ⟨t,ht,by simpa [path,doubling] using path_⟩

def suffix : Stmt Bool 10:=doubling.seq ((Padded.consume 1 6).seq (emitUnary 6 false))
def fee (e v used : ℕ):=doubleFee e v+(3*used+1+(3*(v*2^e-used)+1))
theorem materialized (s : Tape) (e v used : ℕ) (held:s.reg 1=used):∃t≤fee e v used,∃z,
    Does suffix (ExpCounter.frame s e v) t z ∧ z.out=s.out++List.replicate (v*2^e-used) false:=by
  let a:=ExpCounter.frame s 0 (v*2^e)
  let b:=(a.set 1 0).set 6 (a.reg 6-a.reg 1)
  have one:a.reg 1=used:=held
  have value:b.reg 6=v*2^e-used:=by simp +decide [b,a,ExpCounter.frame,Store.set,update,held]
  obtain ⟨t,ht,path⟩:=multiplied s e v
  have remove:=Padded.consumed a (1:Fin 10) 6 (by decide)
  have append:=emitted b (6:Fin 10) false
  refine ⟨_,?_,_,Does.seq path (Does.seq remove append),?_⟩
  · change t+(3*a.reg 1+1+(3*b.reg 6+1))≤_
    rw [one,value];exact Nat.add_le_add_right ht _
  · change s.out++List.replicate (b.reg 6) false=_
    rw [value]
end Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.materialized


