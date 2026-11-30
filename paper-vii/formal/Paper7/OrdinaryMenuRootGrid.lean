import Paper7.OrdinaryMenuRootSite
import Paper7.OrdinaryMenuPhysicalRoot
import Paper7.OrdinaryMenuBoundedProbe

/-! The numerical grid here uses the very same signed fresh units and
the very same packet-to-wire map used to serialize each counting query.
Only the proof of equality of the two publicly computed exponents is
transported. Its completion is the literal CNF model count. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open OrdinaryMenuDecode NativeShadow NativeMesh NativeBudget NativeOrder CNFCloning
open scoped Classical BigOperators
attribute [local irreducible] PermissionModulusLift.lifted
variable {δ:ℕ}
abbrev Net_ (j:RootJob δ)(A:Type)[CommRing A]:=OrdinaryMenu.graph (h:=j.l.h) (sideOwner j.l.p.F)
  (rows j.l.p) (cols j.l.p) (SourceFormula.physicalTable j.l.p.F (fun _ _=>(1:A)))
abbrev groups(j:RootJob δ):=pages j.l.a 64 (2*j.l.b)
abbrev fixed(j:RootJob δ)(A:Type)[CommRing A]:Packing (j.Net_ A) j.l.a j.groups:=
  packed (sideOwner j.l.p.F) (rows j.l.p) (cols j.l.p) (SourceFormula.physicalTable j.l.p.F (fun _ _=>(1:A)))
    (places j.l.p) j.l.pos j.l.room
def atExponent(j:RootJob δ)(A:Type)[CommRing A](k:ℕ)(same:k=j.l.a):Packing (j.Net_ A) k j.groups:=
  same ▸ j.fixed A
theorem packet_seats (a r b:ℕ) :
    NativePackets.wires (full a (pages a r b))=(seats a r b).n:=by
  have rows:Fintype.card (NativePackets.Row (full a (pages a r b)))=Fintype.card (Seat a r b):=
    Fintype.card_congr (seatChart a r b)
  have w:NativePackets.wires (full a (pages a r b))=Fintype.card (Seat a r b):=by
    simpa only [NativePackets.wires,NativePackets.Row,Fintype.card_sigma,Fintype.card_fin] using rows
  exact w.trans (seats a r b).length_eq.symm
theorem masses(j:RootJob δ)(A:Type)[CommRing A](k:ℕ)(same:k=j.l.a):NativePackets.wires (j.atExponent A k same).P=j.l.M:=by
  subst k
  exact packet_seats j.l.a 64 (2*j.l.b)
def grid(j:RootJob δ)(three:3≤δ):OrdinaryMenuDecode.Grid where
  live:=j.live three
  positive:=by change 0<1;decide
  retained:=by
    rw [show (j.live three).z.u=(j.parent three).u from rfl,depth_]
    have h:NativePrinted.levels j.l.scale.log2 0≤j.l.M:=(active_widths j.l δ j.cut).2.2.1
    simpa only [scale_,NativePrinted.levels,pow_zero,Nat.mul_one] using h
  scaled:=(active_widths j.l δ j.cut).2.2.2
  N:=j.Net_ (Integral j.l.scale 1)
  packets:=j.groups
  F:=j.atExponent _ _ (j.exponent three)
  wires_eq:=j.masses _ _ (j.exponent three)
def models(j:RootJob δ):ℕ:=Fintype.card {x:Fin j.l.p.n→Bool//DefinitionalCNF.Holds j.l.p.F x}
theorem count(j:RootJob δ)(three:3≤δ):contraction (j.grid three).N=(j.models:(j.grid three).A):=
  Native.layout_models j.l _
theorem exact_width(j:RootJob δ)(three:3≤δ):j.models<2^(j.grid three).z.p:=by
  have all_:j.models≤2^j.l.p.n:=by
    apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
    simp
  exact all_.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
def mode {l k:ℕ}(h:k=l)(t:FinitePrecision.Word (k+1)):FinitePrecision.Word (l+1):=h ▸ t
abbrev Ticket(j:RootJob δ)(three:3≤δ):=(t:(j.grid three).z.points)×Fin ((j.grid three).count t)
def probeData(j:RootJob δ)(three:3≤δ)(v:j.Ticket three):Probe.Data:=
  ⟨j.l.scale,(j.grid three).w v.1,1,v.2.val,v.2.isLt.trans_le ((j.grid three).capacity v.1)⟩
def native(j:RootJob δ)(three:3≤δ)(v:j.Ticket three):Layout.Native.Bounded δ:=
  ⟨⟨j.l,j.probeData three v,mode (j.exponent three) v.1.val⟩,j.small⟩
theorem transport (j:RootJob δ)(A:Type)[CommRing A][Algebra TruncatedProbeMenu.Base A]
    (k:ℕ)(h:k=j.l.a)(t:FinitePrecision.Word (k+1))(z:A):
    let f:=j.atExponent A k h
    deformation f.P (leftValue f) (rightValue f) (weights f.P t z)=
      let g:=j.fixed A
      deformation g.P (leftValue g) (rightValue g) (weights g.P (mode h t) z):=by
  subst k;rfl
theorem value(j:RootJob δ)(three:3≤δ)(v:j.Ticket three):
    let n:=(j.native three v).native
    (j.grid three).ordinate v.1 v.2.val=n.q.π (deformation n.q.F.P (leftValue n.q.F) (rightValue n.q.F)
      (weights n.q.F.P n.q.t n.q.point)):=by
  unfold OrdinaryMenuDecode.Grid.ordinate
  rw [NativeShadow.local_eval]
  apply congrArg ((j.grid three).pi_ v.1)
  exact transport j _ _ (j.exponent three) v.1.val ((j.grid three).arg v.2.val)
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.value
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.exact_width
