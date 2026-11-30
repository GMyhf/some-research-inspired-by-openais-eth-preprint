import ClauseTannerMeasured
import BinaryWalshStream
import BinaryCodeConstruct

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryWalsh ETHSharpOuter.BinaryLocal
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

/-- Concrete positive source regression: one declared variable and one
positive singleton clause. This fixes raw source bytes, not any advised
matrix or verdict. -/
def singletonTanner : TannerLeaf := ⟨(1,[[1]]),by decide⟩

theorem singleton_source_rank_semantics (B : Nat) (hB : 0<B) :
    degree 1 B=1 ∧ dimension 1 B=0 ∧ localRows 1 B=1 ∧
    graphRank 1 B=0 ∧ localRank 1 B=0 := by
  have D : degree 1 B=1 := by
    have a := degree_pos (m:=1) (by decide) hB
    have b := degree_le 1 B
    omega
  have R : dimension 1 B=0 := by
    unfold dimension
    rw [D,dimensionFor_self (by decide : 0<1)]
  have T : localRows 1 B=1 := by simp [localRows,D,localCount]
  have cut : localCut (degree 1 B) B (logSize 1)=1 := by simp [localCut,D]
  have g : goodStream 0 1 (gapDenom 1 B) 0=true := by
    apply (goodStream_spec _ _ _ _).2
    intro a ha
    exfalso
    exact ha (by funext j; exact j.elim0)
  have l : rankedGood 1 1 1 0=true := by
    apply (ranked_good_spec _ _ _ _).2
    intro w hw
    simp [forbiddenSmall] at hw
    omega
  refine ⟨D,R,T,?_,?_⟩
  · unfold graphRank
    rw [D,R,←rankedShiftStream_refine]
    simp [rankedShiftStream,rankedFind,g]
  · unfold localRank
    rw [T,cut,D]
    simp [searchRank,rankedFind,l]

/-- Argument-free expected selection for this exact measured canonical
leaf. This theorem validates expected answers, not a machine trace. -/
theorem singleton_fixture (k : Nat) :
    graphRank singletonTanner.m (singletonTanner.B k)=0 ∧
    localRank singletonTanner.m (singletonTanner.B k)=0 := by
  have h : 0<singletonTanner.B k := by
    unfold TannerLeaf.B certifiedB occurrenceCap
    positivity
  exact (singleton_source_rank_semantics _ h).2.2.2

#print axioms singleton_source_rank_semantics
#print axioms singleton_fixture
end SharpETH.GeneralSender.ClauseBank
