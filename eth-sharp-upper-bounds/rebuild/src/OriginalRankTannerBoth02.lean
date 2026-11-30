import OriginalRankTannerRawSource01
import ClauseTannerGatherComposite
import ClauseTannerSingleton

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode

def canonicalWitness (k : Nat) (s : TannerLeaf) : GeneratedWitnesses k :=
  ⟨s,((canonicalGraphSearch k).finalRank s).chosen,((canonicalLocalSearch k).finalRank s).chosen,
    ((canonicalGraphSearch k).finalRank s).chosen_fit,((canonicalLocalSearch k).finalRank s).chosen_fit⟩

/-- Both original first-rank searches run against the actual retained
raw CNF on one ordinary machine and produce the exact ordered pair of
packed matrices. No extra matrix or winner bits are in its source. -/
theorem actual_both_source_searches (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∀ s : TannerLeaf, ∃ t W : Nat,
      FileCall.Returns D d (Fields.word (leafWire s))
        (Fields.word (canonicalWitness k s).raw) t W := by
  obtain ⟨G,g,graph_⟩ := actual_graph_search_on_source k
  obtain ⟨L,l,local_⟩ := actual_local_search_on_source k
  obtain ⟨D,d,A,a,B,b,gather⟩ := gather_ranked_witnesses k G L g l
  refine ⟨D,d,?_⟩
  intro s
  obtain ⟨t,W,first⟩ := graph_ s
  obtain ⟨u,V,second⟩ := local_ s
  obtain ⟨r,rate,result⟩ := gather (canonicalWitness k s) t W u V first second
  exact ⟨r,_,result⟩

set_option maxHeartbeats 4000000 in
theorem actual_both_singleton (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k,
      (∀ s : TannerLeaf, ∃ t W : Nat,
        FileCall.Returns D d (Fields.word (leafWire s))
          (Fields.word (canonicalWitness k s).raw) t W) ∧
      ∃ t W : Nat,
        FileCall.Returns D d (Fields.word (SharpUpper.Canonical.source 1 [[1]]))
          (Fields.word (pair (SharpUpper.Canonical.source 1 [[1]]) (pair [] [false]))) t W := by
  obtain ⟨D,d,run⟩ := actual_both_source_searches k
  refine ⟨D,d,run,?_⟩
  obtain ⟨t,W,result⟩ := run singletonTanner
  have p : 0<singletonTanner.B k := by
    unfold TannerLeaf.B certifiedB occurrenceCap
    positivity
  obtain ⟨D_,R,T,g,l⟩ := singleton_source_rank_semantics (singletonTanner.B k) p
  have bytes : (canonicalWitness k singletonTanner).raw =
      pair (SharpUpper.Canonical.source 1 [[1]]) (pair [] [false]) := by
    have M : singletonTanner.m=1 := rfl
    have wire : leafWire singletonTanner=SharpUpper.Canonical.source 1 [[1]] := rfl
    simp only [GeneratedWitnesses.raw, GeneratedWitnesses.graphBytes, GeneratedWitnesses.localBytes,
      canonicalWitness, SearchSource.finalRank, canonicalGraphSearch, canonicalLocalSearch,
      graphMeta, localMeta, M, wire]
    rw [D_,R,T,g,l]
    decide
  rw [bytes] at result
  exact ⟨t,W,result⟩

#print axioms actual_both_source_searches
#print axioms actual_both_singleton
end SharpETH.GeneralSender.ClauseBank

