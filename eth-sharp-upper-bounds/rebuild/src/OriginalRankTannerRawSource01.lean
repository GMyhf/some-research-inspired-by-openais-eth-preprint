import OriginalRankTannerNestedSource03
import ClauseTannerCanonicalSearch
import ClauseTannerSingleton

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.BinaryCodeParams

def canonicalGraphPoint (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalGraphSearch k).limit s)) : OuterPoint k false :=
  ⟨s,j.val,j.isLt⟩
def canonicalLocalPoint (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalLocalSearch k).limit s)) : OuterPoint k true :=
  ⟨s,j.val,j.isLt⟩

theorem canonical_graph_request (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalGraphSearch k).limit s)) :
    (canonicalGraphPoint k s j).input =
      ((canonicalGraphSearch k).state s j.val).request := rfl

theorem canonical_local_request (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalLocalSearch k).limit s)) :
    (canonicalLocalPoint k s j).input =
      ((canonicalLocalSearch k).state s j.val).request := rfl

#print axioms canonical_graph_request
#print axioms canonical_local_request
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy

def SearchesRaw {α : Type} (a : SearchSource α) : Prop :=
  ∃ Z : Decider, ∃ z : Fin Z.k, ∀ s : α, ∃ t W : Nat,
    FileCall.Returns Z z (Fields.word (a.src s)) (Fields.word (a.finalRank s).out) t W

/-- Bind verified actual candidate computations into the same ladder of
physical search execution. Chosen per-call times here are proof witnesses,
not passed to the machine. The exact cost remains the expression in
actual_search_from_source, before the tariff majorizations. -/
theorem actual_source_ordered_search {α : Type} (a : SearchSource α) (D : Decider) (d : Fin D.k)
    (verified : ∀ s : α, ∀ i : Fin (a.limit s), ∃ t W : Nat,
      FileCall.Returns D d (Fields.word (a.state s i.val).request)
        (Fields.word (mask 2 (acceptScore (a.test s) i.val))) t W) :
    SearchesRaw a := by
  obtain ⟨Z,z,A,b,C,e,K,h,L,v,run⟩ := actual_search_from_source a D d
  refine ⟨Z,z,?_⟩
  intro s
  classical
  choose t W ret using verified s
  let clocks (j : Nat) := if h : j<a.limit s then t ⟨j,h⟩ else 0
  let spaces (j : Nat) := if h : j<a.limit s then W ⟨j,h⟩ else 0
  have exch : ∀ j<a.limit s,FileCall.Returns D d (Fields.word (a.state s j).request)
      (Fields.word (mask 2 (acceptScore (a.test s) j))) (clocks j) (spaces j) := by
    intro j hj
    simpa only [clocks,spaces,dif_pos hj] using ret ⟨j,hj⟩
  obtain ⟨u,hU,res⟩ := run s clocks spaces exch
  exact ⟨u,_,res⟩

theorem actual_graph_search_on_source (k : Nat) : SearchesRaw (canonicalGraphSearch k) := by
  obtain ⟨D,d,check⟩ := actual_graph_outer_callback k
  apply actual_source_ordered_search (canonicalGraphSearch k) D d
  intro s j
  exact check (canonicalGraphPoint k s j)

theorem actual_local_search_on_source (k : Nat) : SearchesRaw (canonicalLocalSearch k) := by
  obtain ⟨D,d,check⟩ := actual_local_outer_callback k
  apply actual_source_ordered_search (canonicalLocalSearch k) D d
  intro s j
  exact check (canonicalLocalPoint k s j)

#print axioms actual_source_ordered_search
#print axioms actual_graph_search_on_source
#print axioms actual_local_search_on_source
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode

/-- A trace regression on the same uniform local-code machine. The
source is genuinely raw, and the one zero coefficient is derived from
proved first-rank semantics, not supplied to the uniform machine. -/
theorem actual_singleton_local_trace (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k,
      (∀ s : TannerLeaf, ∃ t W : Nat,
        FileCall.Returns D d (Fields.word (leafWire s))
          (Fields.word ((canonicalLocalSearch k).finalRank s).out) t W) ∧
      ∃ t W : Nat, FileCall.Returns D d (Fields.word (SharpUpper.Canonical.source 1 [[1]]))
        (Fields.word [false]) t W := by
  obtain ⟨D,d,run⟩ := actual_local_search_on_source k
  refine ⟨D,d,run,?_⟩
  obtain ⟨t,W,result⟩ := run singletonTanner
  have h : 0<singletonTanner.B k := by
    unfold TannerLeaf.B certifiedB occurrenceCap
    positivity
  obtain ⟨deg,_,rows,_,loc⟩ := singleton_source_rank_semantics (singletonTanner.B k) h
  have bytes : ((canonicalLocalSearch k).finalRank singletonTanner).out=[false] := by
    change mask (localRows 1 (singletonTanner.B k)*degree 1 (singletonTanner.B k))
      (localRank 1 (singletonTanner.B k)) = _
    rw [deg,rows,loc]
    decide
  rw [bytes] at result
  exact ⟨t,W,result⟩

#print axioms actual_singleton_local_trace
end SharpETH.GeneralSender.ClauseBank
