import Paper7.PrecisionTransportReachedProbe
import Paper7.AlgebraNativeFrozenPrefixes

/-! The actual child words of every original mode and group supply
the widened ordinate file. Reindex its physical probe order and map
the native words to the stored truncated-extension coordinates. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original.WideProbe
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLagrange.Original NativeValueOracle NativeFinite
  NativeDfsControl NativeDfsControl.Files NativeProbes NativePackets NativeMesh NativeShadow NativeOrder PermissionJetRingRegisters
  PermissionModulusSchedule Polynomial
open scoped Classical Polynomial BigOperators
attribute [local irreducible] Prints PermissionModulusLift.lifted
theorem interpolate_cast {R:Type} [CommRing R] {n m:ℕ} (e:n=m)
    (x y:Fin n→R) (X Y:Fin m→R) (hx:∀i,x i=X (Fin.cast e i)) (hy:∀i,y i=Y (Fin.cast e i)):
    interpolate x y=interpolate X Y:=by
  subst m;rw [funext hx,funext hy];rfl
structure Family (P:Type) (F:P→ℕ→Type) where
  point:P
  parent:ℕ
  kids:F point parent
def children (point:Point) (parent:ℕ):Type:=(t:point.1.frozen.Point)→point.1.frozen.Probe→point.1.frozen.Choice (point.1.z.p-1) t→Fin 64→
  NativeWords.Word point.1.ring (point.1.frozen.work (point.1.z.p-1) parent t)
abbrev Calls:=Family Point children
abbrev Calls.b (z:Calls):=z.point.1
abbrev Calls.t (z:Calls):=z.point.2
abbrev Calls.W (z:Calls):=width z.point z.parent
abbrev Calls.N (z:Calls):=PublicLagrange.N z.point
abbrev Calls.φ (z:Calls):NativeWords.Word z.b.ring z.W→+*AlgebraWord z.b.f z.W z.b.z.ell:=
  (NativeWordJet.equiv (AdjoinRoot z.b.f) z.W z.b.z.ell).toRingHom
def Calls.full (z:Calls) (i:z.b.frozen.Probe):NativeWords.Word z.b.ring z.W:=
  ∑β : z.b.frozen.Choice (z.b.z.p-1) z.t,∏g,z.kids z.t i β g
def Calls.values (z:Calls) (j:ℕ):AlgebraWord z.b.f z.W z.b.z.ell:=
  if hj:j<z.N then z.φ (z.full ⟨j,(z.b.arity_count z.t).symm ▸ hj⟩) else 0
def Calls.job (z:Calls):Job:=⟨z.point,z.parent,z.values⟩
def Calls.result (z:Calls):=(interpolate (fun i:Fin z.N=>NativeDfsProbe.node z.b.f (degree z.b.s.scale) z.W z.b.z.ell i.val)
  (fun i=>z.values i.val))
theorem original_samples:Prints (src∘Calls.job) (out∘Calls.job):=retained.reindex Calls.job
theorem original_coefficient (z:Calls) (r:Fin (count (height (wires z.b.F.P) z.b.z.u) z.t)):
    z.φ (z.b.frozen.localWords z.b.numeric (z.b.z.p-1) z.parent z.kids z.t r)=z.result.coeff r.val:=by
  let G:=z.b.frozen;let D:=z.b.numeric
  let loc:=fun i:G.Probe=>NativeWords.reduce z.b.ring z.W (D.coeff (G.probes z.t i))
  let pts:=fun i:Fin z.N=>NativeDfsProbe.node z.b.f (degree z.b.s.scale) z.W z.b.z.ell i.val
  have sep:Separated loc:=by
    intro i j ne;change IsUnit (NativeWords.reduce z.b.ring z.W _-NativeWords.reduce z.b.ring z.W _)
    rw [←map_sub];exact (G.probe_separated D z.t i j ne).map _
  have rel:=congrFun (Frozen.retain_map (q:=count (height (wires z.b.F.P) z.b.z.u) z.t) z.φ loc sep z.full) r
  have c:=z.b.arity_count z.t
  have hloc (i:G.Probe):z.φ (loc i)=pts (Fin.cast c i):=
    Placed.probe_value z.b.f z.W z.b.z.ell (degree z.b.s.scale) i.val ((i.isLt.trans_eq c).trans_le (z.b.capacity z.t))
  have hv (i:G.Probe):z.φ (z.full i)=z.values (Fin.cast c i).val:=by
    dsimp only [Calls.values,Fin.coe_cast];rw [dif_pos (i.isLt.trans_eq c)]
  have align:=interpolate_cast c (z.φ ∘loc) (z.φ ∘z.full) pts (fun i=>z.values i.val) hloc hv
  exact rel.trans (congrArg (fun P:(_)[X]=>P.coeff r.val) align)
end Paper7.NativeRow.PublicFile.Original.WideProbe
#print axioms Paper7.NativeRow.PublicFile.Original.WideProbe.original_coefficient
