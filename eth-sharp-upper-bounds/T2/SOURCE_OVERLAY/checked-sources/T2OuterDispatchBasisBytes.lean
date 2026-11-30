import T2TannerBasisFullCharge

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal
open NativeDfsLeaf.MaskFile (mask size)
theorem t2_rank_pair_length (a b : Word) : (Files.pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length a b

theorem t2_tanner_state_bytes {α : Type} (f : SearchSource α) (s : α) (j : Nat) :
    (f.state s j).encode.length = 6*f.rw s+4+(f.dataFields s).2.length+4 := by
  unfold SearchSource.state
  exact render_length _ _ _ _ _ _ _

theorem t2_tanner_end_bytes {α : Type} (f : SearchSource α) (s : α) :
    (f.endBank s).encode.length = 6*f.rw s+4+(f.dataFields s).2.length+4 := by
  unfold SearchSource.endBank searchEnd
  simp only [Bank.encode,t2_rank_pair_length,size]
  omega

theorem t2_tanner_meta_bytes (m B : Nat) :
    (tannerMetadata m B).length =
      2*gapDenom m B+2*degree m B+2*dimension m B+2*localRows m B+
        localCut (degree m B) B (logSize m)+4 := by
  unfold tannerMetadata
  simp only [t2_rank_pair_length,List.length_replicate,tally]
  omega

theorem t2_tanner_outer_point_bytes {k : Nat} {b : Bool} (s : OuterPoint k b) :
    s.input.length = 4*(s.meta_.1+1)+s.meta_.2.length+2 := by
  unfold OuterPoint.input
  simp only [t2_rank_pair_length,FinishedRank.src,size,OuterPoint.chosen]
  omega

theorem t2_tanner_witness_bytes {k : Nat} (s : GeneratedWitnesses k) :
    s.graphBytes.length=(graphMeta k s.leaf).1 ∧
      s.localBytes.length=(localMeta k s.leaf).1 ∧
      s.leafGraph.length=2*(leafWire s.leaf).length+1+(graphMeta k s.leaf).1 ∧
      s.raw.length=2*(leafWire s.leaf).length+2*(graphMeta k s.leaf).1+
        (localMeta k s.leaf).1+2 := by
  refine ⟨size _ _, size _ _, ?_, ?_⟩
  · simp only [GeneratedWitnesses.leafGraph,t2_rank_pair_length,GeneratedWitnesses.graphBytes,size]
  · simp only [GeneratedWitnesses.raw,t2_rank_pair_length,GeneratedWitnesses.graphBytes,
      GeneratedWitnesses.localBytes,size]
    omega

theorem t2_tanner_basis_frame_bytes {k : Nat} (s : BasisLauncher k) :
    s.raw.length=2*s.addr+1+(leafWire s.leaf).length ∧
      s.prep.raw.length=2*s.addr+1+(canonicalWitness k s.leaf).raw.length := by
  simp only [BasisLauncher.raw,BasisLauncher.prep,BasisPrelude.raw,t2_rank_pair_length,List.length_replicate,tally]
  exact ⟨trivial,trivial⟩

#print axioms t2_tanner_state_bytes
#print axioms t2_tanner_end_bytes
#print axioms t2_tanner_meta_bytes
#print axioms t2_tanner_outer_point_bytes
#print axioms t2_tanner_witness_bytes
#print axioms t2_tanner_basis_frame_bytes
end SharpETH.GeneralSender.ClauseBank
