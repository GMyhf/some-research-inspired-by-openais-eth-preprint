import Paper7.OrdinaryMenuPhysicalProbeCapacity
import Paper7.OrdinaryMenuBoundaryGenuine
import Paper7.OrdinaryMenuRootScale

/-! The actual physical left-record and edge counts determine the real
root mesh and field capacity on every nonzero-dimensional source.
These identities apply on both physical layouts below any degree cutoff. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open PermissionModulusSchedule
open scoped Classical
theorem geometry_threshold (p:Formula) (pos:0<ar p):SourceSchedule.cutoff 0≤lam p:=by
  unfold SourceSchedule.cutoff
  simp only [Nat.zero_add,Nat.clog_one_right]
  change 0<2*(lam p/131072) at pos
  exact max_le (by omega) (by omega)
theorem original_mesh (p:Formula) (k:ℕ) (level:k=lam p):
    NativePrinted.exponent k 0=ar p ∧ NativePrinted.levels k 0=lam p/131072:=by
  subst k
  simp [NativePrinted.exponent,NativePrinted.levels,ar]
theorem two_records (p:Formula) (v:ℕ) (pos:0<ar p) (level:Nat.clog 2 v=lam p):2≤v:=by
  by_contra! small
  have below:Nat.clog 2 v≤Nat.clog 2 1:=Nat.clog_mono_right 2 (by omega)
  rw [level] at below
  have hi:=geometry_threshold p pos
  have high:131072≤lam p:=(Nat.le_max_left _ _).trans hi
  rw [Nat.clog_one_right] at below
  omega

namespace Linear
theorem file_level (l:Layout):Nat.clog 2 l.variables_=lam l.p:=
  Layout.record_log l 0 (geometry_threshold _ l.pos)
theorem file_probes (l:Layout):
    1+l.M*(2*2^l.a-1)≤2^degree (2^Nat.clog 2 l.variables_):=by
  have records:s0 l.p≤l.variables_:=by change s0 l.p≤s0 l.p+l.fresh*2+l.marked*2;omega
  exact wire_room l.p l.variables_ l.M records l.pos (Layout.balance l)
end Linear
namespace Positive
open OrdinaryMenuPublic.Boundary.Literal
theorem ordinary_balance (n:Physical):n.obj.v+M0 n.p=n.obj.m+s0 n.p:=by
  let names:=WireHeight.names copies_ n.p
  let ids:Fin names.n≃Fin n.obj.m:=names.name.trans n.obj.edges.symm
  have counted:=Fintype.card_congr ids
  simp only [Fintype.card_fin] at counted
  change M0 n.p+(data_ n.p).fresh*2=n.obj.m at counted
  change (s0 n.p+(data_ n.p).fresh*2)+M0 n.p=n.obj.m+s0 n.p
  omega
theorem true_edges (n:Physical):n.obj.m=SourceSchedule.physical (lam n.p):=by
  have room:4+13*SourceSchedule.bits (lam n.p)≤lam n.p:=(SourceSchedule.room (geometry_threshold _ n.active)).2.1
  rw [←SourceSchedule.actual_size room]
  change (64^ar n.p*64^ar n.p)*(copies_ n.p*4)*2^ar n.p=
      64^(2*ar n.p)*(copies_ n.p*4*2^ar n.p)
  rw [two_mul,pow_add]
  ring
theorem file_level (n:Physical):Nat.clog 2 n.obj.v=lam n.p:=by
  rw [←Layout.level_]
  apply SourceSchedule.original_size
  rw [Layout.level_,←true_edges n]
  exact ordinary_balance n
theorem file_probes (n:Physical):
    1+n.obj.m*(2*2^ar n.p-1)≤2^degree (2^Nat.clog 2 n.obj.v):=by
  have records:s0 n.p≤n.obj.v:=by change s0 n.p≤s0 n.p+(data_ n.p).fresh*2;omega
  exact wire_room n.p n.obj.v n.obj.m records n.active (ordinary_balance n)
end Positive
#print axioms Linear.file_level
#print axioms Linear.file_probes
#print axioms Positive.file_level
#print axioms Positive.file_probes
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
