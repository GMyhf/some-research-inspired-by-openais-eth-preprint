import Paper7.CircuitOracleCircuitNormalized

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
open Preparation Probes CircuitScan ReductionLanguages

def feeFactor (e v used : ℕ):=(10*v+5)*e+1+(3*used+1+(3*v+1))
theorem fee_bound (e v used : ℕ):fee e v used≤feeFactor e v used*2^e:=by
  let c:=2^e
  have hc:1≤c:=Nat.one_le_two_pow
  have addC (b : ℕ):b≤b*c:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hc
  have lead:1+(10*(v*c)+4)≤(10*v+5)*c:=by nlinarith only [addC 5]
  have main:doubleFee e v≤((10*v+5)*e+1)*c:=by
    change (1+(10*(v*c)+4))*e+1≤_
    nlinarith only [Nat.mul_le_mul_right e lead,hc]
  have tail:3*used+1+(3*(v*c-used)+1)≤(3*used+1+(3*v+1))*c:=by
    nlinarith only [Nat.sub_le (v*c) used, addC (3*used+2)]
  exact (Nat.add_le_add main tail).trans_eq (Nat.add_mul _ _ _).symm

def headFee (p K D n : ℕ):=let v:=n+n+2;let u:=n^p
  readFee n n n+1+prefixFee n n+1+(preserveCost n n+(K*(n+1)^D+
    (squareSeedCost n u u n+3*(10*v+6)*v^2)))+3
def factor (p K D n : ℕ):=headFee p K D n+feeFactor (n^p) ((n+n+2)^2) (usedSize n n)
theorem factor_poly (p K D : ℕ):PolyBound (factor p K D):=by
  unfold factor headFee feeFactor readFee WidthReader.price prefixFee preserveCost squareSeedCost usedSize
  dsimp only
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

theorem rate (a : Exponent):∃K D,∀s B w l n,s≤n→B≤n→w≤n→l≤n→
    runtime a s B w l≤K*(n+1)^D*2^(a.ticks w):=by
  obtain ⟨k,d,root_⟩:=price a
  obtain ⟨K,D,poly⟩:=factor_poly a.numerator k d
  refine ⟨K,D,?_⟩
  intro s B w l n hs hB hw hl
  let b:=baseSize s l
  let v:=n+n+2
  let p:=a.numerator
  let u:=n^p
  let e:=a.ticks w
  let c:=2^e
  have hv:b≤v:=by dsimp [b,baseSize,v];omega
  have hp:w^p≤u:=Nat.pow_le_pow_left hw p
  have he:e≤u:=(RootMachine.at_most (a.denominator-1) (w^p)).trans hp
  have rat:rationalFee a w≤k*(n+1)^d:=(root_ w).trans (by gcongr)
  have clk:PowerCounter.clock b 2≤3*(10*v+6)*v^2:=(CapClock.clock_mono b v 2 hv).trans (PowerCounter.clock_bound v 2 (by dsimp [v];omega))
  have pre:readFee s B w+1+prefixFee s l+1+(preserveCost s w+(rationalFee a w+(squareSeedCost s (w^p) e l+PowerCounter.clock b 2)))+3≤headFee p k d n:=by
    unfold headFee readFee WidthReader.price prefixFee preserveCost squareSeedCost
    dsimp only
    gcongr
  have ft:feeFactor e (b^2) (usedSize s l)≤feeFactor u (v^2) (usedSize n n):=by unfold feeFactor usedSize;gcongr
  have ht:fee e (b^2) (usedSize s l)≤feeFactor u (v^2) (usedSize n n)*c:=
    (fee_bound ..).trans (Nat.mul_le_mul_right c ft)
  have h1:headFee p k d n≤headFee p k d n*c:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (headFee p k d n) (show 1≤c from Nat.one_le_two_pow)
  apply le_trans _ (Nat.mul_le_mul_right c (poly n))
  unfold runtime charge
  change _≤(headFee p k d n+feeFactor u (v^2) (usedSize n n))*c
  rw [Nat.add_mul]
  change readFee s B w+1+prefixFee s l+1+(preserveCost s w+(rationalFee a w+(squareSeedCost s (w^p) e l+(PowerCounter.clock b 2+fee e (b^2) (usedSize s l)))))+3≤_
  omega

theorem header_fits (C : Gates.Circuit w):CircuitEncoding.Code.width w C.gates≤(Gates.File.write C).length:=by
  unfold Gates.File.write
  simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
  omega
end Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.rate
