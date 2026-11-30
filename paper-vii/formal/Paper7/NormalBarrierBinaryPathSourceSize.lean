import Paper7.NormalBarrierBinaryPathRootAddress
import Paper7.NormalBarrierTimedChoice

/-! Count the source DAG, all supplemental tap numbers and fair bits.
The emitted root graph and each authentic historical vertex query have
polynomial lengths in that original bit size plus the witness width. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open NativePhysicalSlots.File Geometry CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
def extent (x:Experiment):=x.a.raw.length+x.a.width
theorem tap_bytes (p:Geometry.Job):p.taps.length≤2*(p.a.width*p.a.graph.E)+p.a.width:=by
  have h:(∑i:Fin p.a.width,(p.q.wire i).val)≤p.a.width*p.a.graph.E:=by
    calc
      _≤∑_i:Fin p.a.width,p.a.graph.E:=Finset.sum_le_sum (fun i _=>(p.q.wire i).isLt.le)
      _=p.a.width*p.a.graph.E:=by simp
  simp only [Job.taps,OwnedTemplateFiles.table,Addresses.frame_length,List.map_ofFn,Function.comp_def,
    tally,List.length_replicate,List.length_ofFn,List.sum_ofFn]
  omega
theorem old_edges (a:ExtensionNetwork.Source):a.graph.E≤a.raw.length:=by
  have paid:a.graph.E≤a.base.source.length:=Direct.OriginalGraph.field_size a.base 0
  change _≤(Files.pair a.base.source a.programs).length
  rw [Product.pair_size];omega
theorem input_bytes (x:Experiment):x.source.length+1≤80*(extent x+2)^2:=by
  let n:=extent x
  have rn:x.a.raw.length≤n:=Nat.le_add_right _ _
  have wn:x.a.width≤n:=Nat.le_add_left _ _
  have en:x.a.graph.E≤n:=(old_edges x.a).trans rn
  have taps:=tap_bytes x.job
  change x.job.taps.length≤2*(x.a.width*x.a.graph.E)+x.a.width at taps
  have tapcap:x.job.taps.length≤2*(n*n)+n:=by
    exact taps.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul wn en)) wn)
  have dim:StatePath.degree x.a.width≤4*(n+1):=(degree_linear x.a.width).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right wn _))
  have z:=x.kit.bytes
  have tape:x.kit.raw.length≤x.kit.cached.length:=by
    unfold Public.cached;rw [Product.pair_size];omega
  change x.kit.cached.length=2*StatePath.degree x.a.width+(2*x.a.width+1)+(2*(x.a.width*(2*StatePath.degree x.a.width+1))+StatePath.degree x.a.width+1)+1 at z
  have bank:x.a.width*(2*StatePath.degree x.a.width+1)≤n*(2*(4*(n+1))+1):=Nat.mul_le_mul wn (by omega)
  change (Files.pair (Files.pair x.a.raw x.job.taps) x.kit.raw).length+1≤80*(n+2)^2
  simp only [Product.pair_size];nlinarith only [rn,wn,dim,bank,z,tape,tapcap,Nat.zero_le n]
theorem graph_bytes:∃C d:ℕ,∀x:Experiment,x.graph.source.length+1≤C*(extent x+1)^d:=by
  have tm:=DensePacketRing.Timed.from_prints Experiment.ordinary (gas:=fun _=>1) (fun _=>Nat.zero_lt_one)
  obtain ⟨A,b,cap⟩:=tm.short_
  have poly:PolyBound (fun n:ℕ=>A*(80*(n+2)^2)^b+1):=
    ((PolyBound.constant A).mul (((PolyBound.constant 80).mul ((PolyBound.identity.add (PolyBound.constant 2)).pow 2)).pow b)).add (PolyBound.constant 1)
  obtain ⟨C,d,P⟩:=poly
  refine ⟨C,d,fun x=>?_⟩
  exact (Nat.add_le_add_right ((cap x).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (input_bytes x) b))) 1).trans (P _)
theorem request_bytes:∃C d:ℕ,∀v:Visit,v.raw.length+1≤C*(extent v.x+1)^d:=by
  obtain ⟨A,b,c⟩:=graph_bytes
  refine ⟨100*A,b,fun v=>?_⟩
  exact (OriginalRequest.length_ v.x.graph v.σ v.i).trans ((Nat.mul_le_mul_left 100 (c v.x)).trans_eq (Nat.mul_assoc ..).symm)
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.request_bytes
