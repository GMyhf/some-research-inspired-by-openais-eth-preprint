import Paper7.CircuitOracleCircuitExponent
import Paper7.CircuitOracleCircuitPowerPad
import Paper7.CircuitOracleCountSeed

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
open Preparation CountBank Probes WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev room:=WordSimulation.MultiTape.Placement.Layout.prefix (show 13≤14 by decide)
def outside (s : ℕ) (p : Wide):Store Bool 14:=Placement.fill room (fun _=>s) p
def lift13 (c : Stmt Bool 13):Stmt Bool 14:=Placement.rename room c
def preserve : List (Transfer.Op 14):=[.move 11 13,.move 10 11]
def preserveCost (s w : ℕ):=3*s+1+(3*w+1+1)
theorem saved (s w : ℕ) (o : Word):Does (Transfer.code preserve) (outside 0 (bank s w 0 (empty o))) (preserveCost s w)
    (outside s (bank w 0 0 (empty o))):=by
  let a:=outside 0 (bank s w 0 (empty o))
  have f:=Transfer.executes preserve a (by trivial)
  have equal:Transfer.output preserve a=outside s (bank w 0 0 (empty o)):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [a,preserve,Transfer.output,Transfer.Op.after,outside,room,bank,outer,Placement.fill,layout,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [equal] at f;exact f

def transferIn : List (Transfer.Op 14):=[.clear 11,.move 10 2,.copyAdd 13 0 5,.inc 6]
def transferSize : List (Transfer.Op 14):=[.copyAdd 0 1 5,.copyAdd 0 1 5,.dec 1,.dec 1]
def baseSize (s l : ℕ):=s+l+2
def usedSize (s l : ℕ):=2*(s+l)+2
def carrier (e used : ℕ) (o : Word):Small:=⟨fun i=>if i=1 then used else if i=2 then e else 0,o⟩
def squareStage (s e l value : ℕ) (o : Word):Store Bool 14:=
  outside s (bank 0 0 0 (PowerCounter.frame (carrier e (usedSize s l) o) (baseSize s l) value 0))
def squareSeed (l : ℕ):Stmt Bool 14:=(Transfer.code transferIn).seq ((CountBank.add 0 (l+2)).seq (Transfer.code transferSize))
def squareSeedCost (s u e l : ℕ):=(2*u+1+(3*e+1+(7*s+2+(1+1))))+((l+2+1)+(7*(s+l+2)+2+(7*(s+l+2)+2+(1+(1+1)))))

theorem seeded (s u e l : ℕ) (o : Word):Does (squareSeed l) (outside s (bank u e 0 (empty o)))
    (squareSeedCost s u e l) (squareStage s e l 1 o):=by
  let a:=outside s (bank u e 0 (empty o))
  let b:=Transfer.output transferIn a
  let h:=b.set 0 (b.reg 0+(l+2))
  have first:=Transfer.executes transferIn a (by simp +decide [a,transferIn,Transfer.ready,Transfer.Op.ready,Transfer.Op.after,
    outside,room,bank,outer,Placement.fill,layout,empty,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update])
  have mid:=CountBank.added b (0:Fin 14) (l+2)
  have last:=Transfer.executes transferSize h (by simp +decide [h,b,a,transferSize,transferIn,Transfer.ready,Transfer.Op.ready,Transfer.Op.after,
    Transfer.output,outside,room,bank,outer,Placement.fill,layout,empty,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update])
  have end_:Transfer.output transferSize h=squareStage s e l 1 o:=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [h,b,a,transferIn,transferSize,Transfer.output,Transfer.Op.after,squareStage,
        carrier,baseSize,usedSize,outside,room,bank,outer,Placement.fill,layout,empty,PowerCounter.frame,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update] <;>omega
    · rfl
  rw [end_] at last
  have actual:=Does.seq first (Does.seq mid last)
  have clock:Transfer.cost transferIn a+(l+2+1+Transfer.cost transferSize h)=squareSeedCost s u e l:=by
    simp +decide [h,b,a,transferIn,transferSize,Transfer.output,Transfer.cost,Transfer.Op.price,Transfer.Op.after,squareSeedCost,
      outside,room,bank,outer,Placement.fill,layout,empty,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    omega
  rw [clock] at actual;exact actual

end Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.seeded
