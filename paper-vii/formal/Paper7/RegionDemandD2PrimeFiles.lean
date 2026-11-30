import Paper7.RegionDemandD2BatchLoop
import Paper7.CircuitBlocksD2MeasuredInteger
/-! The ordinary prime-test dispatch and exact transcript/CRT wrappers.
A composite or even candidate immediately contributes an empty record. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.Batch CircuitBlocks.Boundary.Monomial.Batch.Measured
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

def branch (gate:ℕ) (j:Item):Event:=if odd j.q then .advance (enter gate (request j)) else .complete []
theorem branch_site (gate:ℕ):Nonempty (Emitter request (branch gate)):=by
  let go:=((enter_file gate (copy request)).tag false).tag false
  let skip:=constant request [true]
  exact emit ((NativeDfsLeaf.MaskFile.choose tagged go skip).congr (by intro j;unfold branch;cases odd j.q <;>rfl)).computes

def Candidate (self prime:ℕ):=CallSite (fun v:Item×(ℕ→ℕ)=>request v.1) (fun v=>candidate v.1) (fun v=>incoming v.1 v.2)
    (fun v=>Event.complete (emitted v.1 v.2)) prime self
theorem candidate_site (self prime:ℕ):Nonempty (Candidate self prime):=
  Frames.split _ _ _ _ _ _ (formed.reindex (fun x:Item×(ℕ→ℕ)=>x.1)).computes (returned.tag true).computes

def initialWord (u:Source):Word:=false::NativeDfsBatch.state (bare u) 0 (N u) []
def BatchSite (self loop_:ℕ):=CallSite (fun f:Weighted=>bare f.u) (fun f=>initialWord f.u) transcript
    (fun f=>Event.complete (numeral f)) loop_ self

theorem batch_site (self loop_:ℕ):Nonempty (BatchSite self loop_):=by
  let p:=fun u:Source=>(⟨bare u,N u⟩:NativeDfsBatch.Problem)
  have init:Prints bare initialWord:=(initial.then_ (NativeDfsBatch.initialized.reindex p)).tag false
  exact Frames.split _ _ _ _ _ _ (init.reindex Weighted.u).computes (postprocess.tag true).computes

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.batch_site
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.candidate_site
