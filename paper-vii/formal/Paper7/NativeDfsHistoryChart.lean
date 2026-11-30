import Paper7.NativeDfsHistoryOrdinate
import Paper7.NativeDfsOriginChildren
/-! All interpolation samples computed from the actual archive
determine every coefficient of the original integral local chart,
at the nominal precision of this retained point. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeNetwork NativePackets NativeShadow NativeOrder NativeMesh NativeDfsLagrange.Original
open NativeDfsSchedule PermissionModulusSchedule PermissionJetRingRegisters Polynomial
open scoped Polynomial

abbrev Level.f (b:Level):=PermissionModulusLift.lifted b.s.scale
abbrev Level.hm (b:Level):=PermissionModulusLift.monic b.s.scale
abbrev Level.deg (b:Level):=real_degree b.s.scale
abbrev Level.numeric (b:Level):=numericOrder b.hm (by have h:=b.deg;omega) b.z.ell
abbrev Level.frozen (b:Level):=Placed.frozen b.s b.L b.H b.scale b.z.ell
def Level.point_at (b:Level) (t:b.z.points) (j:Fin (b.q t).N):=
  NativeDfsProbe.node b.f (degree b.s.scale) (b.w t) b.z.ell j.val

theorem Level.capacity (b:Level) (t:b.z.points):(b.q t).N≤2^(degree b.s.scale):=
  probe_capacity b.s.scale b.s.delta b.s.depth b.s.E (by have h:=b.s.large;omega) b.s.active b.mesh.scaled

theorem Level.arity_count (b:Level) (t:b.z.points):wires b.F.P*(2^(b.s.a+1)-1)+1=(b.q t).N:=by
  change wires b.F.P*(2^(b.s.a+1)-1)+1=1+b.s.E*(2*2^b.s.a-1)
  rw [Placed.wire_number b.s b.L b.H,pow_succ,Nat.mul_comm (2^b.s.a) 2,Nat.add_comm]

theorem Level.local_bound (b:Level) (t:b.z.points):((localPoly b.F t).map (b.φ t)).natDegree<(b.q t).N:=by
  have prior:=NativeDfsOrigin.local_degree b.numeric b.frozen (toRational_injective b.hm b.z.ell) t
  change (localPoly b.F t).natDegree<wires b.F.P*(2^(b.s.a+1)-1)+1 at prior
  rw [b.arity_count t] at prior
  exact (natDegree_map_le ..).trans_lt prior

theorem Level.point_value (b:Level) (t:b.z.points) (j:Fin (b.q t).N):b.φ t (b.arg j.val)=b.point_at t j:=
  Placed.probe_value b.f (b.w t) b.z.ell (degree b.s.scale) j.val (j.isLt.trans_le (b.capacity t))

theorem Level.separated (b:Level) (t:b.z.points):NativeProbes.Separated (b.point_at t):=by
  letI:Fact (Irreducible (b.f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible b.s.scale⟩
  change NativeProbes.Separated (fun j:Fin (b.q t).N=>NativeDfsProbe.node b.f (degree b.s.scale) (b.w t) b.z.ell j.val)
  rw [dim b.s.scale]
  exact NativeDfsProbe.separated b.f b.hm b.deg (b.w t) b.z.ell (b.q t).N
    (b.q t).pos b.mesh.jet ((dim b.s.scale) ▸ b.capacity t)

theorem Level.chart (b:Level) (t:b.z.points):
    (b.mesh.sampled b.values t).P=(localPoly b.F t).map (b.φ t):=by
  let P:=(localPoly b.F t).map (b.φ t)
  let loc:=b.point_at t
  let q:=b.q t
  have vals (j:Fin q.N):q.sample (b.values t) j.val=P.eval (loc j):=by
    change (b.q t).sample (b.values t) j.val=P.eval (b.point_at t j)
    rw [b.ordinate t j,←b.point_value t j]
    exact (eval₂_at_apply ..).symm.trans (eval_map ..).symm
  change NativeProbes.interpolate loc (fun j:Fin q.N=>q.sample (b.values t) j.val)=P
  rw [funext vals]
  exact NativeProbes.interpolate_exact loc (b.separated t) P (b.local_bound t)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Level.chart
