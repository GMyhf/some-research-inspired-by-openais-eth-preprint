import Paper7.OrdinaryMenuBoundaryRootDirectory
import Paper7.OrdinaryMenuBoundarySingleDigit
import Paper7.OrdinaryMenuBoundaryIntegral
import Paper7.OrdinaryMenuRootGrid

/-! Interpolation of complete single-probe returns on the positive-only
packing. The numerical point schedule agrees with the public schedule
because the positive root has its original physical edge count. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout SourceSeats SourceFormula SourceHost NativeNetwork NativePackets
open NativeDfsControl NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open OrdinaryMenuDecode NativeShadow NativeMesh NativeBudget NativeOrder CNFCloning
open scoped Classical BigOperators
attribute [local irreducible] PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
abbrev net (j:Job (δ:=δ)) (A:Type) [CommRing A] := SourceSeats.host (sideOwner j.l.p.F)
  (LiteralFiles.rows j.l.p) (LiteralFiles.cols j.l.p) (physicalTable j.l.p.F (fun _ _=>(1:A))) (copies_ j.l.p)
abbrev pages_ (j:Job (δ:=δ)) := pages j.l.a 64 (copies_ j.l.p)
abbrev chosen (j:Job (δ:=δ)) := Boundary.placement (sideOwner j.l.p.F) (LiteralFiles.rows j.l.p)
  (LiteralFiles.cols j.l.p) (LiteralFiles.places j.l.p) j.l.pos (geometry j three).scarce
abbrev packing (j:Job (δ:=δ)) (A:Type) [CommRing A] : Packing (net j A) j.l.a (pages_ j) :=
  pack (net j A) (chosen three j)
def atExponent (j:Job (δ:=δ)) (A:Type) [CommRing A] (k:ℕ) (same:k=j.l.a) :
    Packing (net j A) k (pages_ j) := same ▸ packing three j A
theorem wires_ (j:Job (δ:=δ)) (A:Type) [CommRing A] (k:ℕ) (same:k=j.l.a) :
    NativePackets.wires (atExponent three j A k same).P=j.l.M := by
  subst k
  exact (RootJob.packet_seats j.l.a 64 (copies_ j.l.p)).trans (mass j three)
def grid (j:Job (δ:=δ)) : OrdinaryMenuDecode.Grid where
  live:=live three j
  positive:=by change 0<1;decide
  retained:=by
    rw [show (live three j).z.u=(parent three j).u from rfl,depth]
    have h:NativePrinted.levels j.l.scale.log2 0≤j.l.M:=(active_widths j.l δ j.cut).2.2.1
    simpa only [scale_,NativePrinted.levels,pow_zero,Nat.mul_one] using h
  scaled:=(active_widths j.l δ j.cut).2.2.2
  N:=net j (Integral j.l.scale 1)
  packets:=pages_ j
  F:=atExponent three j _ _ (exponent three j)
  wires_eq:=wires_ three j _ _ (exponent three j)

theorem models (j:Job (δ:=δ)) : contraction (grid three j).N=(j.models:(grid three j).A) :=
  Physical.root (geometry j three)
theorem count_width (j:Job (δ:=δ)) : j.models<2^(grid three j).z.p := j.exact_width three

abbrev Ticket (j:Job (δ:=δ)) := (t:(grid three j).z.points)×Fin ((grid three j).count t)
def data_ (j:Job (δ:=δ)) (q:Ticket three j) : Probe.Data :=
  ⟨j.l.scale,(grid three j).w q.1,1,q.2.val,q.2.isLt.trans_le ((grid three j).capacity q.1)⟩
def sample (j:Job (δ:=δ)) (q:Ticket three j) : Physical.Bounded δ :=
  ⟨physical j three (data_ three j q) (RootJob.mode (exponent three j) q.1.val),j.small⟩
theorem move (j:Job (δ:=δ)) (A:Type) [CommRing A] [Algebra TruncatedProbeMenu.Base A]
    (k:ℕ) (h:k=j.l.a) (t:FinitePrecision.Word (k+1)) (z:A) :
    let f:=atExponent three j A k h
    deformation f.P (leftValue f) (rightValue f) (weights f.P t z)=
      let g:=packing three j A
      deformation g.P (leftValue g) (rightValue g) (weights g.P (RootJob.mode h t) z) := by
  subst k
  rfl
private theorem reduced_eval (g:OrdinaryMenuDecode.Grid) (t:g.z.points) (i:ℕ) :
    g.ordinate t i=g.pi_ t (deformation g.F.P (leftValue g.F) (rightValue g.F)
      (weights g.F.P t.val (g.arg i))) := congrArg (g.pi_ t) (NativeShadow.local_eval g.F t (g.arg i))

attribute [local irreducible] NativePackets.deformation NativePackets.weights NativeNetwork.leftValue NativeNetwork.rightValue
  NativeDfsActive.Placed.reduceAt NativeDfsProbe.Integral.liftPoint SourceSeats.pack Boundary.placement

private def originalValue (j:Job (δ:=δ)) (q:Ticket three j) :=
  let g:=grid three j
  let f:=packing three j (Integral j.l.scale 1)
  g.pi_ q.1 (deformation f.P (leftValue f) (rightValue f)
    (weights f.P (RootJob.mode (exponent three j) q.1.val) (g.arg q.2.val)))

private theorem from_grid (j:Job (δ:=δ)) (q:Ticket three j):
    (grid three j).ordinate q.1 q.2.val=originalValue three j q := by
  let g:=grid three j
  exact (reduced_eval g q.1 q.2.val).trans (congrArg (g.pi_ q.1)
    (move three j (Integral j.l.scale 1) _ (exponent three j) q.1.val (g.arg q.2.val)))

private def fromPhysical (n:Physical) :=
  let d:=n.d
  let T:=physicalTable n.p.F (fun _ _=>(1:Integral d.s d.ell))
  let F:=pack (SourceSeats.host (sideOwner n.p.F) (LiteralFiles.rows n.p) (LiteralFiles.cols n.p) T (copies_ n.p))
    (Boundary.placement (sideOwner n.p.F) (LiteralFiles.rows n.p) (LiteralFiles.cols n.p) (LiteralFiles.places n.p) n.active n.scarce)
  Placed.reduceAt d.f d.w d.ell (deformation F.P (leftValue F) (rightValue F)
    (weights F.P n.t (NativeDfsProbe.Integral.liftPoint d.f d.ell (PermissionModulusSchedule.degree d.s) d.i)))

private theorem physical_target (n:Physical):
    fromPhysical n=n.obj.π (deformation n.obj.F.P (leftValue n.obj.F) (rightValue n.obj.F)
      (weights n.obj.F.P n.obj.t n.obj.point)) := rfl

private theorem physical_sample (j:Job (δ:=δ)) (q:Ticket three j):
    originalValue three j q=fromPhysical (sample three j q).physical := rfl

private theorem at_sample (j:Job (δ:=δ)) (q:Ticket three j):
    let n:=(sample three j q).physical.obj
    originalValue three j q=n.π (deformation n.F.P (leftValue n.F) (rightValue n.F)
      (weights n.F.P n.t n.point)) := (physical_sample three j q).trans (physical_target (sample three j q).physical)

theorem value (j:Job (δ:=δ)) (q:Ticket three j) :
    let n:=(sample three j q).physical.obj
    (grid three j).ordinate q.1 q.2.val=n.π (deformation n.F.P (leftValue n.F) (rightValue n.F)
      (weights n.F.P n.t n.point)) := (from_grid three j q).trans (at_sample three j q)

def cut (j:Job (δ:=δ)) := j.l.M/(4*2^j.l.a)
theorem cut_eq (j:Job (δ:=δ)) : cut j=64^j.l.a*64^j.l.a*copies_ j.l.p := by
  have power:=Boundary.Schedule.full_power j.l.p.F δ (j.cut.trans_eq (level_eq j.l.p).symm)
  unfold OrdinaryMenuThreshold.CountSchedule.dim at power
  rw [level_eq] at power
  unfold cut
  rw [real_mass j.l δ j.cut]
  exact power
private theorem packing_power {a b r:ℕ} {U V A:Type} [Fintype U] [Fintype V] [CommRing A]
    [Algebra TruncatedProbeMenu.Base A] (own:U×Bool→V) (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r)
    (names:Order U) (hot:0<a) (h:∀x y,16*SourceHost.oldLoad own l c x y<SourceSeats.height a b)
    (T:OrdinaryMenu.Tensors own A) {u:ℕ} (within:u≤a) (t:Points a u) (z:A) :
    let f:=pack (SourceSeats.host own l c T b) (Boundary.placement own l c names hot h)
    (2:A)^(r^a*r^a*b)∣(localPoly f t).eval z := by
  change (2:A)^(r^a*r^a*b)∣(localPoly (pack (SourceSeats.host own l c T b) (Boundary.placement own l c names hot h)) t).eval z
  rw [local_eval]
  let i:Fin a:=⟨_,t.property.2.trans_le within⟩
  exact SourceSeats.Boundary.full (SourceSeats.host own l c T b) (Boundary.placement own l c names hot h)
    (OrdinaryMenuPublic.row own l c (SourceSeats.height a b)) (colWord own l c (SourceSeats.height a b))
    (Boundary.labels own l c names hot h) (Boundary.positive own l c names hot h T)
    (algebraMap TruncatedProbeMenu.Base A) i t.val (NativeShadow.active t) z

theorem integral_power (j:Job (δ:=δ)) (A:Type) [CommRing A] [Algebra TruncatedProbeMenu.Base A]
    {k u:ℕ} (same:k=j.l.a) (within:u≤k) (t:Points k u) (z:A) :
    let G:=atExponent three j A k same
    (2:A)^(cut j)∣(localPoly G t).eval z := by
  subst k
  rw [cut_eq]
  exact packing_power (sideOwner j.l.p.F) (LiteralFiles.rows j.l.p) (LiteralFiles.cols j.l.p) (LiteralFiles.places j.l.p)
    j.l.pos (geometry j three).scarce (physicalTable j.l.p.F (fun _ _=>(1:A))) within t z
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.models
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.value
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.integral_power
