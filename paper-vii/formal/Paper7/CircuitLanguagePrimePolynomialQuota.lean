import Paper7.CircuitLanguagePrimeFlexible
import Paper7.CircuitOracleCounterPower

/-! Compute a fixed polynomial prime quota from the actual measured
original length. The exponent and coefficient are independent of x. -/
namespace Paper7.CircuitLanguages.Preparation.PolynomialPrimes
open Relativized Counter ReductionLanguages PrimeStream WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def base_ (c n : ℕ):=n+(c+2)
def quota_ (c e n : ℕ):=(base_ c n)^(e+2)
def init_ (c : ℕ):Stmt Bool 18:=(copyAdd 12 0 5).seq ((CountBank.add 0 (c+2)).seq (.inc 6))
def finish_ : List (Transfer.Op 18):=[.move 6 14,.clear 0,.inc 15,.inc 15]
def setQuota (c e : ℕ):=(init_ c).seq ((Placement.rename (layout (by decide : 10≤18)) (PowerCounter.raised (e+2))).seq (Transfer.code finish_))
def price (c e n : ℕ):=(7*n+2+(c+2+1+1))+(PowerCounter.clock (base_ c n) (e+2)+(3*quota_ c e n+1+(2*base_ c n+1+(1+(1+1)))))

theorem set_ (c e n d : ℕ) (out : Word):
    Does (setQuota c e) (top (params n d 0 0 0 0) out) (price c e n) (top (params n d (quota_ c e n) 2 0 0) out):=by
  let g:=params n d 0 0 0 0
  let s:=top g out
  let a:=s.set 0 (s.reg 0+s.reg 12)
  let b:=a.set 0 (a.reg 0+(c+2))
  let B:=base_ c n
  let S:=CountBank.empty out
  let placed:=fun h=>host (by decide : 10≤18) g (PowerCounter.frame S B h 0)
  have copy:=copied s (12:Fin 18) 0 5 (by decide) (by decide) (by decide) rfl
  have more:=CountBank.added a (0:Fin 18) (c+2)
  have one : Does (.inc 6) b 1 (b.set 6 (b.reg 6+1)):=Does.inc b (6:Fin 18)
  have init : b.set 6 (b.reg 6+1)=placed 1:=by
    ext j
    · fin_cases j <;>simp +decide [a,b,s,g,B,placed,S,base_,top,params,host,layout,PowerCounter.frame,
        CountBank.empty,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [init] at one
  have pow_:=Placement.exact (PowerCounter.powered S B (e+2)) (layout (by decide : 10≤18)) s.reg
  change Does _ (placed 1) _ (placed (quota_ c e n)) at pow_
  let end_:=placed (quota_ c e n)
  have last_:=Transfer.executes finish_ end_ (by trivial)
  have fee_ : Transfer.cost finish_ end_=3*quota_ c e n+1+(2*B+1+(1+(1+1))):=rfl
  have done_ : Transfer.output finish_ end_=top (params n d (quota_ c e n) 2 0 0) out:=by
    ext j
    · fin_cases j <;>simp +decide [end_,g,placed,S,finish_,Transfer.output,Transfer.Op.after,top,params,host,layout,
        PowerCounter.frame,CountBank.empty,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [fee_,done_] at last_
  exact Does.seq (Does.seq copy (Does.seq more one)) (Does.seq pow_ last_)

theorem enough (c e n : ℕ):n*(c*(n+1)^e)<quota_ c e n:=by
  let B:=base_ c n
  have le:n+1≤B:=by dsimp [B,base_];omega
  have c_le:c<B:=by dsimp [B,base_];omega
  have big:0<B:=by omega
  have inner:n*c<B*B:=Nat.mul_lt_mul_of_le_of_lt (by omega) c_le big
  have p:=Nat.pow_le_pow_left le e
  have pos : 0<B^e:=Nat.pow_pos big
  change _<B^(e+2)
  rw [pow_add,pow_two]
  calc
    _ = (n*c)*(n+1)^e:=by ring
    _ ≤ (n*c)*B^e:=Nat.mul_le_mul_left _ p
    _ < (B*B)*B^e:=Nat.mul_lt_mul_of_pos_right inner pos
    _ = _:=Nat.mul_comm .. 

theorem polynomial (c e : ℕ):PolyBound (price c e):=by
  have N:=PolyBound.identity
  have B:PolyBound (base_ c):=N.add (PolyBound.constant (c+2))
  have Q:PolyBound (quota_ c e):=B.pow (e+2)
  have hp:PolyBound (fun n=>PowerCounter.clock (base_ c n) (e+2)):=
    (((PolyBound.constant (e+2+1)).mul (((PolyBound.constant 10).mul B).add (PolyBound.constant 6))).mul Q).dominated
      (fun n=>PowerCounter.clock_bound _ _ (by unfold base_;omega))
  unfold price
  repeat' first | exact N | exact B | exact Q | exact hp | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

end Paper7.CircuitLanguages.Preparation.PolynomialPrimes
#print axioms Paper7.CircuitLanguages.Preparation.PolynomialPrimes.set_
#print axioms Paper7.CircuitLanguages.Preparation.PolynomialPrimes.polynomial

