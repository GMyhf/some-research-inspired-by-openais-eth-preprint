import Paper7.PrecisionTransportActualBudget
import Paper7.AlgebraNativeFrozenWords

/-! The top-down width belongs to this reached physical parent. Its
nominal child precision is the seventh live schedule cell, and its
clearing budget is recomputed from the same archived graph. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
  NativeShadow NativePackets NativeProbes NativeDfsLagrange.Original
attribute [local irreducible] Prints Computes
def childSource (z:PublicLagrange.At×ℕ):Files.Word:=Files.pair (PublicLagrange.raw z.1) (tally z.2)
theorem frozen_budget (b:Level):b.frozen.poleBudget=budget b.s.a b.z.u b.s.E:=by
  change budget b.s.a b.z.u (wires b.F.P)=_;rw [Placed.wire_number b.s b.L b.H]
theorem frozen_width (b:Level) (t:b.z.points) (w:ℕ):
    b.frozen.work (b.z.p-1) w t=max (b.w t) (budget b.s.a b.z.u b.s.E+w):=by
  rw [Frozen.work,frozen_budget];apply congrArg (fun v=>max v _)
  change b.z.p-1+NativeBudget.extra (wires b.F.P) t+1=b.z.p+NativeBudget.extra b.s.E t
  rw [Placed.wire_number b.s b.L b.H];have pos:0<b.z.p:=b.mesh.parent.ppos;omega
theorem child_width:Prints childSource (fun z=>tally (z.1.1.frozen.work (z.1.1.z.p-1) z.2 z.1.2)):=by
  let c:=copy childSource;let lv:=fun z:PublicLagrange.At×ℕ=>z.1.1
  let q:=fun z:PublicLagrange.At×ℕ=>(z.1.1.q z.1.2).node
  let low:=fun z:PublicLagrange.At×ℕ=>z.1.1.w z.1.2
  have origin:Prints childSource (PublicSweep.raw∘lv):=c.first.first.both c.first.second.first
  have nominal:Prints childSource (fun z=>tally (low z)):=c.first.second.then_ ((NodePoint.field 7).reindex q)
  let high:=fun z:PublicLagrange.At×ℕ=>budget z.1.1.s.a z.1.1.z.u z.1.1.s.E+z.2
  have bigger:Prints childSource (fun z=>tally (high z)):=(origin.then_ (guard.reindex lv)).tallyAdd c.second
  apply (nominal.tallyAdd (NativePublicNumbers.sub childSource high low bigger nominal)).congr
  intro z;apply congrArg tally;rw [frozen_width];change low z+(high z-low z)=max (low z) (high z);omega
end Paper7.NativeRow.PublicFile.Original
#print axioms Paper7.NativeRow.PublicFile.Original.child_width
