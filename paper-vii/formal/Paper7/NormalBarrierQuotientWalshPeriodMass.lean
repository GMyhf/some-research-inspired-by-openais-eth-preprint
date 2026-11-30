import Paper7.NormalBarrierQuotientWalshFlagValues
import Paper7.NormalBarrierQuotientWalshCoordinates
import Paper7.CircuitLanguageExactWidthSharpMass

/-! The order used by the frequency tape is a bijection, so counting the
actual true comparison bytes gives the exact cardinality of the period
space and a short score for comparing dimensions. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest
open QuadraticVerifier QuadraticVerifier.RankReduction.Physical.Walsh TraceSlices
open CircuitLanguages CircuitLanguages.Preparation
open scoped Classical

def marks (h : X k → Bool) := (cube k).map (fun u => decide (u∈periods h))
def count_ (h : X k → Bool) := (marks h).count true
def score (h : X k → Bool) := Fields.natField (count_ h)

theorem count_exact (h : X k → Bool) : count_ h = 2^(k-dimension h) := by
  let e := (enumerate k).trans (Coordinates.reverse_ k).toEquiv
  let p := fun j => decide (Coordinates.big k j∈periods h)
  have bytes : marks h=(List.range (2^k)).map p := by rw [marks,Coordinates.cube_order,List.map_map];rfl
  rw [count_,bytes,CountCompiler.Sharp.entries_count,←multiplicity]
  rw [←Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e (fun i => ?_)
  change decide (Coordinates.big k i.val∈periods h)=true ↔ Coordinates.big k i.val∈periods h
  exact decide_eq_true_iff

theorem size (h : X k → Bool) : (score h).length=2*(k-dimension h+1)+1 := by
  rw [score,Fields.field_size,count_exact,Fields.width,Nat.log2_two_pow]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest.count_exact
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest.size
