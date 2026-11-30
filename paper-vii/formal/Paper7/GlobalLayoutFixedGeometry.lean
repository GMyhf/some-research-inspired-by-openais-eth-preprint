import Paper7.GlobalLayoutFixedLegal
import Paper7.NativeValueProbeSlots

/-! The reply serializes the selected geometry itself. It includes the
packet and slot of each named physical edge, both port bits, and all
orientation symbols, alongside the full, ordered numerical point rows. -/
noncomputable section
namespace Paper7.GlobalLayout.FixedGeometry
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive NativeDfsActive.History
open NativeDfsLeaf FixedLegal CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

def first (a:FixedReply.Root):FixedReply.Ix:=⟨a,⟨0,Nat.two_pow_pos _⟩⟩
def query (a:FixedReply.Root):ModeSample.At:=
  let t:=(FixedReply.point (first a)).2
  ⟨a.level,t,⟨0,by rw [←a.level.arity_count t];exact Nat.succ_pos _⟩⟩
def geometry (a:FixedReply.Root):=ProbeSlots.raw (query a)
def reply (a:FixedReply.Root):=pair (geometry a) (FixedReply.reply a)
theorem packed:Prints FixedReply.raw geometry:=by
  have at_:Prints FixedReply.raw (fun a=>PublicLagrange.raw (FixedReply.point (first a))):=
    ((copy FixedReply.raw).both (constant _ (tally 0))).then_
      (PublicSweep.source.reindex (fun a:FixedReply.Root=>FixedReply.ix (first a)))
  have probe:Prints FixedReply.raw (ModeSample.raw∘query):=at_.both (constant _ (tally 0))
  exact probe.then_ (ProbeSlots.generate.reindex query)

theorem table (collapse:CountsInFP):Prints FixedReply.raw reply:=packed.both (FixedReply.table collapse)
theorem original (collapse:CountsInFP):Prints FixedLegal.source (reply∘FixedLegal.root):=
  FixedLegal.boot.then_ ((table collapse).reindex FixedLegal.root)
end Paper7.GlobalLayout.FixedGeometry
#print axioms Paper7.GlobalLayout.FixedGeometry.packed
#print axioms Paper7.GlobalLayout.FixedGeometry.original
