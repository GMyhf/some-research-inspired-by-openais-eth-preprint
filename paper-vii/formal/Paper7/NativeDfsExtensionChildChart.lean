import Paper7.NativeDfsExtensionOrdinate
import Paper7.NativeDfsHistoryChart
/-! The same M(2L−1)+1 consecutive residues separate the chart in the
one chosen extension. Its interpolation is the integral local polynomial
reduced at precisely this retained point's nominal width. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsActive NativeDfsActive.History NativeNetwork NativePackets NativeShadow NativeOrder NativeMesh
open NativeDfsSchedule PermissionJetRingRegisters Polynomial
open scoped Polynomial
abbrev Layer.f (b:Layer):=b.field.f
abbrev Layer.hm (b:Layer):=b.field.monic
abbrev Layer.deg (b:Layer):=b.field.deg
abbrev Layer.numeric (b:Layer):=numericOrder b.hm (by have h:=b.deg;omega) 1

theorem Layer.fits (b:Layer):PermissionModulusSchedule.degree b.s.scale≤b.field.e:=by
  have h:=b.s.large
  have size:2≤b.s.scale:=by have k:=(Nat.log2_le_self _).trans (Nat.div_le_self b.s.scale b.s.delta);omega
  rw [b.sameScale] at size ⊢
  exact b.input.capacity size
abbrev Layer.frozen (b:Layer):=NativeDfsExtension.frozen b.s b.field.toProfile b.L b.H b.geo.scale b.fits 1
def Layer.point_at (b:Layer) (t:b.z.points) (j:Fin (b.q t).N):=
  NativeDfsProbe.node b.f b.field.e (b.w t) 1 j.val
theorem Layer.capacity (b:Layer) (t:b.z.points):(b.q t).N≤2^b.field.e:=
  point_room b.s b.field.toProfile b.geo.scale b.fits
theorem Layer.arity_count (b:Layer) (t:b.z.points):wires b.F.P*(2^(b.s.a+1)-1)+1=(b.q t).N:=by
  change wires b.F.P*(2^(b.s.a+1)-1)+1=1+b.s.E*(2*2^b.s.a-1)
  rw [Placed.wire_number b.s b.L b.H,pow_succ,Nat.mul_comm (2^b.s.a) 2,Nat.add_comm]
theorem Layer.local_bound (b:Layer) (t:b.z.points):((localPoly b.F t).map (b.φ t)).natDegree<(b.q t).N:=by
  have prior:=NativeDfsOrigin.local_degree b.numeric b.frozen (toRational_injective b.hm 1) t
  change (localPoly b.F t).natDegree<wires b.F.P*(2^(b.s.a+1)-1)+1 at prior
  rw [b.arity_count t] at prior
  exact (natDegree_map_le ..).trans_lt prior
theorem Layer.point_value (b:Layer) (t:b.z.points) (j:Fin (b.q t).N):b.φ t (b.arg j.val)=b.point_at t j:=
  Placed.probe_value b.f (b.w t) 1 b.field.e j.val (j.isLt.trans_le (b.capacity t))
theorem Layer.separated (b:Layer) (t:b.z.points):NativeProbes.Separated (b.point_at t):=by
  letI:Fact (Irreducible (b.f.map PermissionCoordinateUnramified.red)):=⟨b.field.irred⟩
  exact NativeDfsProbe.separated b.f b.hm b.deg (b.w t) 1 (b.q t).N (b.q t).pos (by decide) (b.capacity t)
def Layer.sampled (b : Layer) (t : b.z.points) : MeshPoint :=
  ⟨b.field,(b.q t).node,b.geo.mesh.parent.ppos,b.capacity t,sample b.field (b.q t) (b.values t)⟩
theorem Layer.chart (b:Layer) (t:b.z.points):
    (b.sampled t).chart.polynomial=(localPoly b.F t).map (b.φ t):=by
  let P:=(localPoly b.F t).map (b.φ t)
  let loc:=b.point_at t
  let q:=b.q t
  have vals (j:Fin q.N):sample b.field q (b.values t) j.val=P.eval (loc j):=by
    change sample b.field (b.q t) (b.values t) j.val=P.eval (b.point_at t j)
    rw [b.ordinate t j,←b.point_value t j]
    exact (eval₂_at_apply ..).symm.trans (eval_map ..).symm
  change NativeProbes.interpolate loc (fun j:Fin q.N=>sample b.field q (b.values t) j.val)=P
  rw [funext vals]
  exact NativeProbes.interpolate_exact loc (b.separated t) P (b.local_bound t)
end Paper7.NativeDfsExtension
