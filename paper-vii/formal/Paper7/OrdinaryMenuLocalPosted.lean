import Paper7.OrdinaryMenuLinearLocalTemplates
import Paper7.OrdinaryMenuLinearNamedRoot

/-! Read the single-group packet bound at the actual posted nominal precision of the original signed clause host. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets NativeMesh NativeShadow
open ModeLabels OrdinaryMenuCore.Padded CNFCloning OrdinaryPermissions DefinitionalCNF
open scoped Classical
variable {A S L:Type} [CommRing A] [CommRing S] [CommRing L] [Algebra ℚ L]
    [Algebra TruncatedProbeMenu.Base A] {I:Type} [Fintype I]
    (D:NativeShadow.Order S A L) (basis:Module.Basis I TruncatedProbeMenu.Base A)
namespace NumberedRoot
variable {a h u:ℕ} {E V:Type} [Fintype E] [Fintype V]
    (own:E×Bool→V) (l:V→SourceSeats.Word a 64) (c:E→SourceSeats.Word a 64)
    (T:OrdinaryMenu.Tensors own A) (names:OrdinaryMenuPublic.Order E) (ha:0<a)
    (fit:∀x y,adjust (oldLoad own l c x y)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
    (hu:0<u) (ua:u≤a) (room:u≤Observations.mass a h)
    (nodes:Points a u→Fin (Observations.mass a h*(2^(a+1)-1)+1)→S) (sep:∀t,NativeProbes.Separated (nodes t))

theorem local_mask:Boundary.CanonicalWords D basis (frozen own l c T names ha fit hu ua room nodes sep)
    (Observations.mass a h/(16*(64*64))):=by
  intro p t j β g
  let G:=frozen own l c T names ha fit hu ua room nodes sep
  have value:=canonical_word own l c T names ha fit (RingHom.id A) hu ua room nodes sep D basis p t j β g
  refine (congrArg (fun x=>(2:NativeWords.Word A (G.index p t+1))^(Observations.mass a h/(16*(64*64)))∣x) value).mpr ?_
  exact local_group own l c _ names ha fit _ _ _ ((NativeWords.reduce A _).comp (D.coeff.comp D.base))
    (NativeShadow.active t) _ g
end NumberedRoot

namespace LinearSource
open Boundary.Scheduled
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)
    (nodes:Points s.dim_ s.depth_→Fin (Observations.mass s.dim_ (blocks s)*(2^(s.dim_+1)-1)+1)→S)
    (sep:∀t,NativeProbes.Separated (nodes t))

theorem local_posted:Boundary.CanonicalWords D basis (signedRoot (R:=A) s G eq_ nodes sep)
    (SourceSchedule.physical s.level_/(16*(64*64))):=by
  rw [←mass_eq s]
  exact Boundary.CanonicalWords.transport D basis (LiteralPorts.actual s.F G s.rows s.cols (order s).name eq_)
    (sourceRoot (R:=A) s G nodes sep) (NumberedRoot.local_mask D basis (sideOwner s.F) s.rows s.cols (s.oldTables G)
      s.ports s.active (quarter_fits s) (root_room s).1 (root_room s).2.1 (root_room s).2.2 nodes sep)
#print axioms local_posted
end LinearSource
#print axioms NumberedRoot.local_mask
end Paper7.OrdinaryMenuPublic
