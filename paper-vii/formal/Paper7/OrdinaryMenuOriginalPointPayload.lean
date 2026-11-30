import Paper7.OrdinaryMenuOriginalProbeClocks
import Paper7.NativeDfsPublicProbePayload

/-! Replacing the dyadic clock by the genuine source record count
preserves each numerical probe and the argument/modulus bytes printed
for that ordinal. This holds at every available precision. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
open NativeDfsActive NativeDfsLagrange.Original NativePacketPublicSource
open TruncatedProbeMenu PermissionModulusSchedule OrdinaryMenuDecode
open scoped Polynomial

def withSize (d:Probe.Data) (s:ℕ) (h:degree d.s=degree s):Probe.Data:=
  ⟨s,d.w,d.ell,d.i,d.fits.trans_le (congrArg (fun e:ℕ=>2^e) h).le⟩

private def bytes (f:Base[X]) (hm:f.Monic) (n w ell i:ℕ) (e:f.natDegree=n+1):List Bool:=
  payloadFile f hm e ((NativeWordJet.equiv (AdjoinRoot f) w ell).symm (NativeDfsProbe.node f (n+1) w ell i))

private theorem equal_bytes {f g:Base[X]} {n m:ℕ} (polys:f=g) (dims:n=m)
    (hf:f.Monic) (hg:g.Monic) (a:f.natDegree=n+1) (b:g.natDegree=m+1) (w ell i:ℕ):
    bytes f hf n w ell i a=bytes g hg m w ell i b:=by
  cases polys
  cases dims
  rfl

private theorem equal_nodes {f g:Base[X]} {d e:ℕ} (polys:f=g) (dims:d=e) (ell i:ℕ):
    HEq (NativeDfsProbe.Integral.liftPoint f ell d i) (NativeDfsProbe.Integral.liftPoint g ell e i):=by
  cases polys
  cases dims
  rfl

theorem exact (d:Probe.Data) (s:ℕ) (h:degree d.s=degree s):
    d.payload=(withSize d s h).payload ∧
    HEq (NativeDfsProbe.Integral.liftPoint d.f d.ell (degree d.s) d.i)
      (NativeDfsProbe.Integral.liftPoint (withSize d s h).f d.ell (degree s) d.i):=by
  have same:=identical h
  have n:n0 d.s=n0 s:=Nat.add_right_cancel (((dim d.s).symm.trans h).trans (dim s))
  exact ⟨equal_bytes same n d.hm (withSize d s h).hm d.deg (withSize d s h).deg d.w d.ell d.i,
    equal_nodes same h d.ell d.i⟩

theorem small_linear (l:Layout) (d:Probe.Data) (dyadic:d.s=2^Nat.clog 2 l.variables_):
    ∃h:degree d.s=degree l.variables_,d.payload=(withSize d l.variables_ h).payload:=by
  have deg:degree d.s=degree l.variables_:=by
    rw [dyadic]
    exact dyadic_degree (two_records _ _ l.pos (Linear.file_level l))
  exact ⟨deg,(exact d _ deg).1⟩

theorem small_positive (n:Boundary.Literal.Physical) (d:Probe.Data) (dyadic:d.s=2^Nat.clog 2 n.obj.v):
    ∃h:degree d.s=degree n.obj.v,d.payload=(withSize d n.obj.v h).payload:=by
  have deg:degree d.s=degree n.obj.v:=by
    rw [dyadic]
    exact dyadic_degree (two_records _ _ n.active (Positive.file_level n))
  exact ⟨deg,(exact d _ deg).1⟩

#print axioms exact
#print axioms small_linear
#print axioms small_positive
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
