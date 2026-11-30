import Paper7.QuadraticVerifierPhysicalRelayResidual
import Paper7.QuadraticVerifierPhysicalRelayRun

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Charges
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def power (f : Fee):ℕ→Fee | 0=>.fixed 1 | n+1=>.mul (power f n) f
theorem power_eval (f : Fee) (k N : ℕ):(power f k).eval N=(f.eval N)^k:=by
  induction k with
  | zero=>simp [power,Fee.eval]
  | succ k ih=>rw [power,Fee.eval,ih,pow_succ]
def one:Fee:=.fixed 1
def plus1:Fee:=.add .input one
def plus2:Fee:=.add plus1 one
def poly:Fee:=.add (.add one .input) (.mul .input .input)
def extent:Fee:=.add (.add (.fixed 3) .input) (.mul plus1 (.add one poly))
def relay:Fee:=.add (.mul (.fixed 4) extent) (.fixed 2)
def preprocessing (K e : ℕ):Fee:=.mul (.fixed K) (power plus1 e)
def solver (C d : ℕ):Fee:=.mul (.fixed C) (power plus2 d)
def total (K e C d : ℕ):Fee:=.add (.fixed 2)
  (.add (.mul (.fixed 2) (preprocessing K e)) (.add (.mul (.fixed 2) relay) (.mul (.fixed 2) (solver C d))))

theorem extent_fit (qs : List (Poly n)) (a : Result qs):Loader.cost (exchange (Tape.summary a))≤relay.eval (n+qs.length):=by
  let N:=n+qs.length
  have lo:n≤N:=Nat.le_add_right ..;have hi:qs.length≤N:=Nat.le_add_left ..
  have cells:=Layout.monotone lo
  have sum:=record_extent qs a
  have product_:=Nat.mul_le_mul (Nat.add_le_add_right hi 1) (Nat.add_le_add_left cells 1)
  change _≤4*(3+N+(N+1)*(1+polyCells N))+2
  unfold Loader.cost;omega

theorem work (K e C d N v c u t S r : ℕ) (p:0<2^r)
    (print_:v≤K*(N+1)^e) (setup:c≤relay.eval N) (main:u≤2^r*(2*(C*((N+1)+1)^d)))
    (space:S≤C*((N+1)+1)^d) (overall:t≤v+1+(c+1+u)):
    t≤2^r*(total K e C d).eval N ∧ v+1+(v+(c+1+(c+S)))≤(total K e C d).eval N:=by
  let A:=K*(N+1)^e;let B:=relay.eval N;let D:=C*((N+1)+1)^d
  have value:(total K e C d).eval N=2+(2*A+(2*B+2*D)):=by
    simp only [total,preprocessing,solver,power_eval,plus2,plus1,one,Fee.eval];rfl
  have pre:v≤A:=print_;have mid:c≤B:=setup;have s:S≤D:=space
  change u≤2^r*(2*D) at main
  have tally:t≤(A+B+2)+2^r*(2*D):=by omega
  have enlarged:A+B+2≤2^r*(A+B+2):=Nat.le_mul_of_pos_left _ p
  have combine:2^r*(A+B+2)+2^r*(2*D)=2^r*((A+B+2)+2*D):=(Nat.mul_add ..).symm
  rw [value];refine ⟨?_,by omega⟩
  exact tally.trans ((Nat.add_le_add_right enlarged _).trans (combine ▸ Nat.mul_le_mul_left _ (by omega)))

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Charges
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Charges.work

