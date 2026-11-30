import Paper7.NativeDfsActiveChildGeometry
import Paper7.NativeDfsPublicProbePayload
/-! The original ordinal and retained point determine all dimensions
of a probe. Charge decrease propagates the degree/size bound from
the root through every successor. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsSchedule NativeDfsNetwork
open NativeDfsLagrange.Original PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Visit where
  group:Group
  ordinal:ℕ
  within_:ordinal<group.at_.sheet 8
  scaled:group.s.E≤group.s.scale*group.s.scale/2

abbrev Visit.q (z:Visit):=z.group
abbrev Visit.point (z:Visit):=z.q.at_
abbrev Visit.w (z:Visit):=z.point.sheet 7
abbrev Visit.ell (z:Visit):=z.q.z.ell
def Visit.file (z:Visit):Word:=Files.pair z.q.file (tally z.ordinal)

theorem probe_capacity (s δ dep m:ℕ) (lg:0<(s/δ).log2) (act:NativePrinted.leafThreshold s (s/δ).log2<m)
  (size_:m≤s*s/2):1+m*(2*2^(NativePrinted.exponent (s/δ).log2 dep)-1)≤2^(degree s):=by
  let a:=NativePrinted.exponent (s/δ).log2 dep
  have side:2^a≤m:=(NativePhysicalSlots.File.active_grid s δ dep m lg act).2.2
  have mult:=Nat.mul_le_mul_left m (show 2*2^a-1≤2*m by omega)
  have pos:0<m:=(Nat.two_pow_pos a).trans_le side
  have cnt:2*m≤s*s:=by omega
  have small:1+m*(2*2^a-1)≤(2*m)*(2*m):=by nlinarith
  have big:s≤2^log_ s:=(Nat.le_max_right _ _).trans (Nat.le_pow_clog (by decide:1<2) (edges s))
  have four:2^(degree s)=(2^log_ s)^4:=by unfold degree;rw [Nat.mul_comm,pow_mul]
  apply small.trans;rw [four]
  calc
    (2*m)*(2*m)≤(s*s)*(s*s):=Nat.mul_le_mul cnt cnt
    _=s^4:=by ring
    _≤(2^log_ s)^4:=Nat.pow_le_pow_left big 4

def Visit.arg (z:Visit):Probe.Data:=
  ⟨z.q.s.scale,z.w,z.ell,z.ordinal,z.within_.trans_le (probe_capacity z.q.s.scale z.q.s.delta z.q.s.depth z.q.s.E (by have:=z.q.s.large;omega)
    z.q.s.active z.scaled)⟩

theorem Visit.point_:Prints Visit.file (NodePoint.file∘Visit.point):=(copy Visit.file).first.first
theorem Visit.parent_:Prints Visit.file (fun z=>z.q.z.file):=Visit.point_.first

theorem Visit.argField (j:Fin 4):Prints Visit.file (fun z=>tally (z.arg.v j)):=by
  fin_cases j
  · exact Visit.parent_.then_ ((field 3).reindex (fun z:Visit=>z.q.z))
  · exact Visit.point_.then_ ((NodePoint.field 7).reindex Visit.point)
  · exact Visit.parent_.then_ ((field 7).reindex (fun z:Visit=>z.q.z))
  · exact (copy Visit.file).second

theorem Visit.argFile:Prints Visit.file (Probe.Data.source∘Visit.arg):=
  tuple_written Visit.file (fun z=>z.arg.v) Visit.argField

theorem Visit.payload:Prints Visit.file (Probe.Data.payload∘Visit.arg):=
  Visit.argFile.then_ (Probe.payload.reindex Visit.arg)

theorem Visit.modDegree:Prints Visit.file (fun z=>tally z.arg.n):=
  Visit.argFile.then_ (Probe.field_n.reindex Visit.arg)
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Visit.payload
