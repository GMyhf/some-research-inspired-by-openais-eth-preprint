import Paper7.CircuitLanguageUnaryPreparation
import Paper7.ReductionPolynomialSize

/-! Polynomial bounds for the actual short-description to original
pair transduction. The bound holds on malformed descriptions as well
as successful ones, and does not depend on the certificate's contents. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryClock
open Relativized Counter ShortHeader UnaryFields UnaryPreparation ReductionLanguages

def top (k N : ℕ) := N^(k+1)
def amount (k c p N : ℕ) := c*(top k N+1)^p
def powerFee (b k : ℕ) := (k+1)*(10*b+6)*b^k
def capFee (k N : ℕ) := 1+(powerFee (N+1) (k+1)+(3*(N+1)^(k+1)+1))
def parser (k N : ℕ) := (N+N+N+5+1+(8*N+2*N+5)+1+capFee k N)+1+N*(9*top k N+10)
def lengthFee (k c p N : ℕ) := WitnessLength.seedCost N (top k N)+
  (powerFee (top k N+1) p+(1+c*(7*(top k N+1)^p+2)))
def work (k c p N : ℕ) := parser k N+1+1+1+(20*top k N+7)+1+lengthFee k c p N+1+amount k c p N
def bytes (k c p N : ℕ) := 1+((top k N+1)+(top k N+amount k c p N))

theorem pieces (q : Word) (N : ℕ) (le : q.length≤N) :
    (padPart q).n≤N ∧ (widthPart q).n≤N ∧ (payload q).length≤N := by
  have a := partition q
  have b := partition (rest (padPart q))
  change used (padPart q)+(rest (padPart q)).length=q.length at a
  change used (widthPart q)+(payload q).length=(rest (padPart q)).length at b
  unfold used at a b
  omega

theorem budget (k c p : ℕ) (q y : Word) (N : ℕ) (le : q.length≤N) :
    time k c p q≤work k c p N ∧ (tagged k c p q y).length≤bytes k c p N ∧
      count c p (number k q)≤amount k c p N := by
  obtain ⟨d,b,l⟩ := pieces q N le
  have cap : ShortDecoder.cap k q≤top k N := Nat.pow_le_pow_left d _
  have n : number k q≤top k N := ((ShortDecoder.registers k q).2.le.trans (Nat.min_le_right _ _)).trans cap
  have full : CapClock.time (padPart q).n (k+1)≤capFee k N := by
    apply (CapClock.bounded_time ..).trans
    unfold capFee powerFee
    gcongr
  have parse : ShortDecoder.time k q≤parser k N := by dsimp only [ShortDecoder.time,parser];gcongr
  have powfee : PowerCounter.clock (number k q+1) p≤powerFee (top k N+1) p := by
    apply (PowerCounter.clock_bound _ _ (Nat.succ_pos _)).trans
    unfold powerFee;gcongr <;> omega
  have widthFee : WitnessLength.time (padPart q).n (number k q) c p≤lengthFee k c p N := by
    unfold WitnessLength.time lengthFee WitnessLength.seedCost;gcongr
  have width : count c p (number k q)≤amount k c p N := by unfold count amount;gcongr
  refine ⟨?_,?_,width⟩
  · dsimp only [time,work];gcongr
  · simp [tagged,Tagged.pairWord,Fields.unary,Unary.source,WitnessSlice.digits,bytes]
    omega

theorem polynomial (k c p : ℕ) : PolyBound (work k c p) ∧ PolyBound (bytes k c p) ∧ PolyBound (amount k c p) := by
  have a := PolyBound.constant
  have z := PolyBound.identity
  have v := z.pow (k+1)
  have V := v.add (a 1)
  have w := (a c).mul (V.pow p)
  have fee (f : ℕ→ℕ) (h : PolyBound f) (e : ℕ) : PolyBound (fun N=>powerFee (f N) e) :=
    ((a (e+1)).mul (((a 10).mul h).add (a 6))).mul (h.pow e)
  have next := z.add (a 1)
  have guard_ := (a 1).add ((fee _ next (k+1)).add (((a 3).mul (next.pow (k+1))).add (a 1)))
  have dec := (((((((z.add z).add z).add (a 5)).add (a 1)).add ((((a 8).mul z).add ((a 2).mul z)).add (a 5))).add
    (a 1)).add guard_).add (a 1) |>.add (z.mul (((a 9).mul v).add (a 10)))
  have seed := (((a 2).mul z).add (a 1)).add ((((a 7).mul v).add (a 2)).add (a (1+1)))
  have len := seed.add ((fee _ V p).add ((a 1).add ((a c).mul (((a 7).mul (V.pow p)).add (a 2)))))
  have front := ((dec.add (a 1)).add (a 1)).add (a 1)
  have ready := ((front.add (((a 20).mul v).add (a 7))).add (a 1)).add len
  exact ⟨(ready.add (a 1)).add w,(a 1).add (V.add (v.add w)),w⟩

end Paper7.CircuitLanguages.Preparation.UnaryClock
#print axioms Paper7.CircuitLanguages.Preparation.UnaryClock.budget
#print axioms Paper7.CircuitLanguages.Preparation.UnaryClock.polynomial
