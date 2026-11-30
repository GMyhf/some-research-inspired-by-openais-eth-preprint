import Paper7.PrecisionTransportPublicCoefficients
import Paper7.AlgebraPermissionDivisionMachine
import Paper7.NativeJetOddInverse

/-! Compute the actual pole from the two signed integer registers.
All divisibility tests are public bounded-width remainder computations.
The maximum is taken over the printed node's own Taylor indices. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeMesh NativeDfsSchedule.Point.Menu NativeBinary FinitePrecision
open scoped BigOperators Classical
def scan (W z:ℕ):ℕ:=(Finset.range (W+1)).sup (fun i=>if z%2^i=0 then i else 0)
theorem scan_value (W z:ℕ) (nz:z≠0) (fit:z<2^W):scan W z=padicValNat 2 z:=by
  let k:=padicValNat 2 z;have divides:2^k∣z:=(padicValNat_dvd_iff_le nz).mpr le_rfl
  have room:k<W:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).trans_lt fit)
  apply Nat.le_antisymm
  · apply Finset.sup_le;intro i _;split
    next yes=>exact (padicValNat_dvd_iff_le nz).mp (Nat.dvd_of_mod_eq_zero yes)
    next=>exact Nat.zero_le _
  · have got:=Finset.le_sup (s:=Finset.range (W+1)) (f:=fun i=>if z%2^i=0 then i else 0) (Finset.mem_range.mpr (Nat.lt_succ_of_lt room))
    simpa only [if_pos (Nat.mod_eq_zero_of_dvd divides)] using got
def evaluatedPole (W:ℕ) (x y:ℤ):ℕ:=if x=0 then 0 else scan W y.natAbs-scan W x.natAbs
theorem computed (W:ℕ) (x y:ℤ) (yn:y≠0) (xs:x.natAbs<2^W) (ys:y.natAbs<2^W):
    evaluatedPole W x y=pole ((x:ℚ)/(y:ℚ)):=by
  by_cases zero_:x=0
  · subst x;simp [evaluatedPole,pole]
  · have nx:(x:ℚ)≠0:=by exact_mod_cast zero_
    have ny:(y:ℚ)≠0:=by exact_mod_cast yn
    rw [evaluatedPole,if_neg zero_,scan_value W _ (Int.natAbs_ne_zero.mpr yn) ys,
      scan_value W _ (Int.natAbs_ne_zero.mpr zero_) xs,pole,padicValRat.div nx ny,padicValRat.of_int,padicValRat.of_int]
    unfold padicValInt;omega
def meshMax (a u M:ℕ) (w:Index a u M→ℕ):ℕ:=Finset.univ.sup (fun i=>evaluatedPole (w i) (left (M:=M) i.1 i.2.val) (right (M:=M) i.1 i.2.val))
theorem max_correct (a u M:ℕ) (w:Index a u M→ℕ) (fit:∀i:Index a u M,
    (left (M:=M) i.1 i.2.val).natAbs<2^w i ∧ (right (M:=M) i.1 i.2.val).natAbs<2^w i):
    meshMax a u M w=budget a u M:=by
  unfold meshMax budget;apply congrArg (Finset.univ.sup);funext i
  rw [computed _ _ _ (nonzero _ _) (fit i).1 (fit i).2,←ratio]
def scanCalls (W:ℕ):=(Finset.range (W+1)).card
def bitCost (W:ℕ):=2*(scanCalls W)*(30*(W+2)^2+2*(W+2))+2*(W+2)
theorem visits (W:ℕ):scanCalls W=W+1 ∧ bitCost W≤80*(W+2)^3:=by
  constructor
  · exact Finset.card_range _
  · unfold bitCost scanCalls;rw [Finset.card_range];nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.max_correct
