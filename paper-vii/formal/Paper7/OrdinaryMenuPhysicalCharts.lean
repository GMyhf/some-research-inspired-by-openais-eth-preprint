import Paper7.NativeDfsTaylorRows
import Paper7.NativeDfsHistoryChart
import Paper7.NativeDfsMeasuredOrigin

/-! Interpolate the true complete ordinates of a specified packing. The
physical mesh header determines the points, widths, dimensions and modulus.
The edge packing may be any of the certified placements on the source host. -/
noncomputable section
namespace Paper7.OrdinaryMenuDecode
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open NativePackets NativeNetwork NativeMesh NativeShadow NativeBudget NativeOrder NativeDfsLagrange.Original
open Polynomial PermissionModulusSchedule PermissionJetRingRegisters TruncatedProbeMenu
open scoped Polynomial BigOperators
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

structure Grid where
  live:Recovery.Live
  positive:0<live.z.ell
  retained:live.z.u≤live.z.site.E
  scaled:live.z.site.E≤live.z.site.scale*live.z.site.scale/2
  N:Net (Integral live.z.site.scale live.z.ell)
  packets:ℕ
  F:Packing N live.z.site.a packets
  wires_eq:wires F.P=live.z.site.E
namespace Grid
abbrev z (b:Grid):=b.live.z
abbrev s (b:Grid):=b.z.site
abbrev f (b:Grid):=PermissionModulusLift.lifted b.s.scale
abbrev A (b:Grid):=Integral b.s.scale b.z.ell
abbrev hm (b:Grid):=PermissionModulusLift.monic b.s.scale
abbrev deg (b:Grid):=real_degree b.s.scale
abbrev numeric (b:Grid):=numericOrder b.hm (by have h:=b.deg;omega) b.z.ell
abbrev node (b:Grid)(t:b.z.points):NodePoint:=⟨b.z,t⟩
abbrev w (b:Grid)(t:b.z.points):=(b.node t).sheet 7
abbrev count (b:Grid)(t:b.z.points):=(b.node t).sheet 8
abbrev pi_ (b:Grid)(t:b.z.points):=Placed.reduceAt b.f (b.w t) b.z.ell
def arg (b:Grid)(j:ℕ):b.A:=NativeDfsProbe.Integral.liftPoint b.f b.z.ell (degree b.s.scale) j
def ordinate (b:Grid)(t:b.z.points)(j:ℕ):=(b.pi_ t) ((localPoly b.F t).eval (b.arg j))
def sampled (b:Grid)(t:b.z.points):Sampled:=⟨b.node t,b.live.ppos,b.positive,b.scaled,b.ordinate t⟩
theorem slots (b:Grid)(t:b.z.points):wires b.F.P*(2^(b.s.a+1)-1)+1=b.count t:=by
  change wires b.F.P*(2^(b.s.a+1)-1)+1=1+b.s.E*(2*2^b.s.a-1)
  rw [b.wires_eq,pow_succ,Nat.mul_comm (2^b.s.a) 2,Nat.add_comm]
theorem capacity (b:Grid)(t:b.z.points):b.count t≤2^degree b.s.scale:=
  probe_capacity b.s.scale b.s.delta b.s.depth b.s.E (by have p:=b.s.large;omega) b.s.active b.scaled
theorem chart_degree (b:Grid)(t:b.z.points):((localPoly b.F t).map (b.pi_ t)).natDegree<b.count t:=by
  apply (natDegree_map_le ..).trans_lt;rw [←b.slots t]
  rw [←natDegree_map_eq_of_injective (toRational_injective b.hm b.z.ell),
    local_global b.F (toRational b.f b.z.ell) (b.numeric.coeff.comp b.numeric.base) t]
  let F:=globalPoly b.F (toRational b.f b.z.ell)
  have deg_:F.natDegree≤wires b.F.P*(2^(b.s.a+1)-1):=NativeDeformation.degree _ _ _
  have affine (x y:QCoeff b.f b.z.ell):(C x+C y*X).natDegree≤1:=
    (natDegree_add_le ..).trans (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le ..).trans natDegree_X_le))
  exact Nat.lt_succ_of_le ((natDegree_comp_le ..).trans ((Nat.mul_le_mul deg_ (affine _ _)).trans (Nat.mul_one _).le))
theorem chart (b:Grid)(t:b.z.points):(b.sampled t).P=(localPoly b.F t).map (b.pi_ t):=by
  let P:=(localPoly b.F t).map (b.pi_ t)
  let x:=fun j:Fin (b.count t)=>NativeDfsProbe.node b.f (degree b.s.scale) (b.w t) b.z.ell j.val
  have point (j:Fin (b.count t)):b.pi_ t (b.arg j.val)=x j:=
    Placed.probe_value b.f _ _ _ _ (j.isLt.trans_le (b.capacity t))
  have vals(j:Fin (b.count t)):b.ordinate t j.val=P.eval (x j):=by
    rw [←point];exact (eval₂_at_apply ..).symm.trans (eval_map ..).symm
  have pos:0<b.w t:=by change 0<b.z.p+extra b.s.E t;exact Nat.add_pos_left b.live.ppos _
  letI:Fact (Irreducible (b.f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible b.s.scale⟩
  have sep:NativeProbes.Separated x:=by
    unfold x;rw [dim b.s.scale]
    exact NativeDfsProbe.separated b.f b.hm b.deg (b.w t) b.z.ell (b.count t) pos b.positive ((dim b.s.scale) ▸ b.capacity t)
  change NativeProbes.interpolate x (fun j=>b.ordinate t j.val)=P
  rw [funext vals];exact NativeProbes.interpolate_exact x sep P (b.chart_degree t)

theorem rows:Prints (fun q:(b:Grid)×b.z.points=>(q.1.sampled q.2).file)
    (fun q=>NativeDfsOrigin.Table.recordFile (List.ofFn (q.1.sampled q.2).entry)):=
  Sampled.collected.reindex (fun q:(b:Grid)×b.z.points=>q.1.sampled q.2)
end Grid
end Paper7.OrdinaryMenuDecode
#print axioms Paper7.OrdinaryMenuDecode.Grid.chart
#print axioms Paper7.OrdinaryMenuDecode.Grid.rows
