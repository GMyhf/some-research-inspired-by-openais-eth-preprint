import Paper7.CircuitOracleRational
import Paper7.CircuitLanguagePaddingShape
import Paper7.CircuitLanguageCounterTransfers
import Paper7.CircuitLanguageCapClock
import Paper7.WordMultiTapeCounterOutputRebase

/-! Compute the rational padding exponent on physical counter heads
from the decoded width, including width zero and leading-zero fields. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
open Preparation CountBank Probes WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def seed : List (Transfer.Op 13):=[.move 11 0,.inc 6]
def redirect : List (Transfer.Op 13):=[.clear 0,.move 6 11]
def polynomialPower (p : ℕ):Stmt Bool 13:=(Transfer.code seed).seq ((lift (PowerCounter.raised p)).seq (Transfer.code redirect))
def powerFee (w p : ℕ):=(3*w+1+(1+1))+(PowerCounter.clock w p+(2*w+1+(3*w^p+1+1)))

theorem powered (w p : ℕ) (o : Word):Does (polynomialPower p) (bank w 0 0 (empty o)) (powerFee w p) (bank (w^p) 0 0 (empty o)):=by
  let s:=bank w 0 0 (empty o)
  let h:=fun v=>bank 0 0 0 (PowerCounter.frame (empty o) w v 0)
  have fst:=Transfer.executes seed s (by trivial)
  have ftime:Transfer.cost seed s=3*w+1+(1+1):=rfl
  have ps:Transfer.output seed s=h 1:=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [s,h,seed,Transfer.output,Transfer.Op.after,bank,outer,Placement.fill,layout,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,Store.set,update]
    · rfl
  rw [ftime,ps] at fst
  have mid:=placed (PowerCounter.powered (empty o) w p) 0 0 0
  have last:=Transfer.executes redirect (h (w^p)) (by trivial)
  have ltime:Transfer.cost redirect (h (w^p))=2*w+1+(3*w^p+1+1):=rfl
  have finish:Transfer.output redirect (h (w^p))=bank (w^p) 0 0 (empty o):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [h,redirect,Transfer.output,Transfer.Op.after,bank,outer,Placement.fill,layout,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,Store.set,update]
    · rfl
  rw [ltime,finish] at last
  exact Does.seq fst (Does.seq mid last)

def rational (a : Exponent):Stmt Bool 13:=(polynomialPower a.numerator).seq (Padded.rootStart (a.denominator-1))
def rationalFee (a : Exponent) (w : ℕ):=powerFee w a.numerator+Padded.rootFee (w^a.numerator) (a.denominator-1)
theorem exponent (a : Exponent) (w : ℕ) (o : Word):∃t≤rationalFee a w,
    Does (rational a) (bank w 0 0 (empty o)) t (bank (w^a.numerator) (a.ticks w) 0 (empty o)):=by
  obtain ⟨t,ht,root_⟩:=Padded.root_run (w^a.numerator) (a.denominator-1)
  obtain ⟨more,bytes,_,retained⟩:=root_.rebase
  have nil_:more=[]:=by simpa using bytes.symm
  have root:=retained o;rw [nil_,List.append_nil] at root
  exact ⟨_,Nat.add_le_add_left ht _,Does.seq (powered w a.numerator o) root⟩

theorem price (a : Exponent):ReductionLanguages.PolyBound (rationalFee a):=by
  let p:=a.numerator
  have w:=ReductionLanguages.PolyBound.identity
  have plus:=w.add (ReductionLanguages.PolyBound.constant 1)
  have clk:ReductionLanguages.PolyBound (fun n=>PowerCounter.clock n p):=by
    apply (((ReductionLanguages.PolyBound.constant (p+1)).mul
      (((ReductionLanguages.PolyBound.constant 10).mul plus).add (ReductionLanguages.PolyBound.constant 6))).mul (plus.pow p)).dominated
    intro n;exact (CapClock.clock_mono n (n+1) p (Nat.le_succ _)).trans (PowerCounter.clock_bound (n+1) p (Nat.succ_pos _))
  have pow_:ReductionLanguages.PolyBound (fun n : ℕ=>n^p):=w.pow p
  have root_:= (RootMachine.polynomial (a.denominator-1)).comp pow_
  change ReductionLanguages.PolyBound (fun n=>powerFee n p+Padded.rootFee (n^p) (a.denominator-1))
  unfold powerFee Padded.rootFee
  repeat' first | exact w | exact pow_ | exact clk | exact root_ | apply ReductionLanguages.PolyBound.constant | apply ReductionLanguages.PolyBound.add | apply ReductionLanguages.PolyBound.mul
end Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.exponent
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.price
