import Paper7.RegionDemandFrameIteration
import Paper7.NativeDfsLeafMaskStep
import Paper7.NativeDfsLeafEmptyProduct
import Paper7.CircuitBlocksD2RootLocalProgram
/-! D2's actual coefficient product, binary-mask sum, and signed-root
conversion split at their original read points. Their update code is
the existing bit-file routine, including carry, field precision and sign. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitBlocks.Boundary.Monomial.SourceGraph
open Frames

namespace Factor
open Product
def item (v:Factor):Word:=if v.remaining=0 then block v.s v.w v.ell v.updated else state v.context_ v.s v.w v.ell (v.index+1) v.remaining v.updated
def ended (v:Factor):Bool:=decide (v.remaining=0)
theorem update (v:Factor):v.result=ended v::item v:=by by_cases stop:v.remaining=0 <;>simp [Product.Factor.result,item,ended,stop]

theorem site (child self:ℕ):Nonempty (Frames.CallSite Factor.start Factor.req Factor.response
    (fun v=>Frames.loopEvent self (ended v) (item v)) child self):=by
  apply Frames.split _ _ _ _ _ _ Factor.issue.computes
  exact (Factor.resume_.congr update).computes.then_ (Frames.loop_file self ended item).computes
end Factor

namespace Mask
open MaskSum
def ended (v:Sample):Bool:=decide (v.cursor.n+1=2^v.cursor.E)
def item (v:Sample):Word:=if v.cursor.n+1=2^v.cursor.E then block v.s v.w v.ell (v.acc+v.product) else
  state v.ctx v.s v.w v.ell v.N (MaskFile.mask v.cursor.E (v.cursor.n+1)) (v.acc+v.product)
theorem update (v:Sample):v.result=ended v::item v:=by by_cases stop:v.cursor.n+1=2^v.cursor.E <;>simp [Sample.result,ended,item,stop]

theorem site (child self:ℕ):Nonempty (Frames.CallSite Sample.start Sample.request Sample.response
    (fun v=>Frames.loopEvent self (ended v) (item v)) child self):=by
  apply Frames.split _ _ _ _ _ _ Sample.issue.computes
  exact (Sample.resume_.congr update).computes.then_ (Frames.loop_file self ended item).computes
end Mask

theorem signed_root (child self:ℕ):Nonempty (Frames.CallSite Leaf.requested Leaf.oldRequest Leaf.signed
    (fun j=>Event.complete (Leaf.result j)) child self):=by
  apply Frames.split _ _ _ _ _ _ Leaf.request.computes
  exact (Leaf.produced.tag true).computes

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor.site
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Mask.site
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.signed_root
