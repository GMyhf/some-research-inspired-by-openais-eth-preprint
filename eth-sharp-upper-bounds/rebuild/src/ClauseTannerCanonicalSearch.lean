import ClauseTannerSearchSource
import ClauseTannerMeasured
import BinaryWalshStream

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryLocal
open ETHSharpOuter.BinaryWalsh ETHSharpOuter.ETHSharpWalsh.WalshExistence

private theorem capPositive (k : Nat) (s : TannerLeaf) : 0<s.B k := by
  unfold TannerLeaf.B certifiedB occurrenceCap
  positivity

/-- Canonical leaf bits only; the source-domain witness is erased from
the controller input. Uses the exact source streamed Walsh predicate. -/
def canonicalGraphSearch (k : Nat) : SearchSource TannerLeaf where
  src := leafWire
  dataFields := graphMeta k
  test := fun s=>goodStream (dimension s.m (s.B k)) (degree s.m (s.B k)) (gapDenom s.m (s.B k))
  winner := fun s=>graphRank s.m (s.B k)
  hit := by
    intro s
    change rankedShiftStream (dimension s.m (s.B k)) (degree s.m (s.B k))
      (gapDenom s.m (s.B k)) = some (graphRank s.m (s.B k))
    rw [rankedShiftStream_refine]
    exact graphRank_isSome s.m (s.B k) s.property.2 (capPositive k s)
  boot := actual_graph_launch k

def canonicalLocalSearch (k : Nat) : SearchSource TannerLeaf where
  src := leafWire
  dataFields := localMeta k
  test := fun s=>rankedGood (localRows s.m (s.B k)) (degree s.m (s.B k))
    (localCut (degree s.m (s.B k)) (s.B k) (logSize s.m))
  winner := fun s=>localRank s.m (s.B k)
  hit := fun s=>localRank_isSome s.m (s.B k) s.property.2 (capPositive k s)
  boot := actual_local_launch k

#print axioms canonicalGraphSearch
#print axioms canonicalLocalSearch
end SharpETH.GeneralSender.ClauseBank

