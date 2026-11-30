import OriginalRankTannerRawSource01
import ClauseTannerSizedInput

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.PhysicalGreedy
open SharpETH.GeneralSender.TannerZip.Chunks (Input)

/-- Exact length of bytes parsed by the actual nested verifier. -/
theorem packed_inner_source_length (s : InnerSeed) :
    s.source.length = 2*s.threshold+2*s.matrix.width+2*s.matrix.count+3+s.matrix.raw.length := by
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    SharpUpper.Canonical.pair_length a b
  have tallySize (n : Nat) : (tally n).length=n := by simp [tally]
  change (pair (tally s.threshold)
    (pair (tally s.matrix.width) (pair (tally s.matrix.count) s.matrix.raw))).length = _
  simp only [plen,tallySize]
  omega

theorem canonical_graph_inner_raw_length (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalGraphSearch k).limit s)) :
    let w := dimension s.m (s.B k)
    let c := degree s.m (s.B k)
    let h := gapDenom s.m (s.B k)
    (canonicalGraphPoint k s j).graphInner.raw.length = 2*h+2*w+2*c+3+c*w := by
  intro w c h
  change ((canonicalGraphPoint k s j).graphInner.packed.seed).source.length = _
  rw [packed_inner_source_length]
  change 2*h+2*w+2*c+3+(NativeDfsLeaf.MaskFile.mask (c*w) j.val).length=_
  rw [size]

theorem canonical_local_inner_raw_length (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalLocalSearch k).limit s)) :
    let w := degree s.m (s.B k)
    let c := localRows s.m (s.B k)
    let h := ETHSharpOuter.BinaryLocal.localCut w (s.B k) (logSize s.m)
    (canonicalLocalPoint k s j).localInner.raw.length = 2*h+2*w+2*c+3+c*w := by
  intro w c h
  change ((canonicalLocalPoint k s j).localInner.packed.seed).source.length = _
  rw [packed_inner_source_length]
  change 2*h+2*w+2*c+3+(NativeDfsLeaf.MaskFile.mask (c*w) j.val).length=_
  rw [size]

theorem canonical_graph_inner_body_length (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalGraphSearch k).limit s)) :
    let w := dimension s.m (s.B k)
    let c := degree s.m (s.B k)
    let h := gapDenom s.m (s.B k)
    (canonicalGraphPoint k s j).graphInner.packed.state.body.length = 2*h+1+c*(2*w+1) := by
  intro w c h
  change ((canonicalGraphPoint k s j).graphInner.packed.seed).context.length = _
  rw [inner_context_length]
  rfl

theorem canonical_local_inner_body_length (k : Nat) (s : TannerLeaf)
    (j : Fin ((canonicalLocalSearch k).limit s)) :
    let w := degree s.m (s.B k)
    let c := localRows s.m (s.B k)
    let h := ETHSharpOuter.BinaryLocal.localCut w (s.B k) (logSize s.m)
    (canonicalLocalPoint k s j).localInner.packed.state.body.length = 2*h+1+c*(2*w+1) := by
  intro w c h
  change ((canonicalLocalPoint k s j).localInner.packed.seed).context.length = _
  rw [inner_context_length]
  rfl

#print axioms packed_inner_source_length
#print axioms canonical_graph_inner_raw_length
#print axioms canonical_local_inner_raw_length
#print axioms canonical_graph_inner_body_length
#print axioms canonical_local_inner_body_length
end SharpETH.GeneralSender.ClauseBank

