import Paper7.DenseMeshAlgebra
import Paper7.DenseOriginalPolynomial

/-! The actual tapered records feed the original common-denominator
Hermite fold, including its final public shift. Its integral local chart
uses only the genuine creation-time representatives of the two banks. -/
noncomputable section
namespace Paper7.DenseCreation.Root
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive
open NativeDfsLagrange.Original NativeDfsSchedule NativePackets NativeMesh MainUniform MainUniform.Numbers
open DensePacketRing NativeNetwork NativeOrder NativeBudget TruncatedProbeMenu Polynomial
open scoped BigOperators
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 800000

theorem correct (x : Root) (good : x.Good) (t : x.parent.points) :
    (sample x t).P=(NativeShadow.localPoly x.layout t).map (Placed.reduceAt (PermissionModulusLift.lifted x.S) (sample x t).w 1) := by
  exact (shape x t).trans ((Packed.polynomial_result (x.point t).request (good t).1 (good t).2).trans (mapped x t).symm)

def entryList (x : Root) (t : x.parent.points) : List (NativeDfsOrigin.Table.Entry x.live.H) := List.ofFn (sample x t).entry
def done_ (x : Root) : Recovery.Completed := ⟨x.live,x.parent.order.flatMap (entryList x)⟩
def output (x : Root) := x.done_.problem.output

theorem physically : Timed source output gas := by
  let suffix := fun x=>pair (stream record x) (source x)
  have hdr : Computes suffix (fun x=>x.live.source) := (copy suffix).computes.second.first
  have rows : Computes suffix (fun x=>NativeDfsOrigin.Table.recordFile x.done_.rows) := by
    apply (copy suffix).computes.first.congr;intro x
    have h := NativeDfsOrigin.Table.PointRecords.flatten_records (x.parent.order.map (x.entryList))
    simpa only [stream,done_,record,←List.flatMap_def,List.flatMap_map,entryList] using h.symm
  have prep : Computes suffix (Recovery.Completed.source ∘ done_) := hdr.both rows
  have final_ := Recovery.Completed.requested.computes.then_ (Recovery.recovered.reindex Recovery.Completed.problem)
  exact all_rows.after (prep.then_ (final_.reindex done_)) (fun _=>Nat.zero_lt_succ _)

end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.correct
#print axioms Paper7.DenseCreation.Root.physically
