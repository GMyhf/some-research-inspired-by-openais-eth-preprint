import Paper7.OrdinaryMenuBoundaryNamedRoot
import Paper7.OrdinaryMenuBoundaryPostedWords
import Paper7.AlgebraNativePublicTerminal

/-! The datum read by the native root is the posted basis-coordinate
representative of this exact positive-only file. Its true reduced
word carries the boundary factor at every posted address. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary
open DefinitionalCNF CNFCloning OrdinaryPermissions NativeNetwork NativePackets NativeMesh NativeShadow
open scoped Classical
variable {R S L:Type} [CommRing R] [CommRing S] [CommRing L] [Algebra ℚ L]
  [Algebra TruncatedProbeMenu.Base R] {I:Type} [Fintype I] (D:NativeShadow.Order S R L)
  (basis:Module.Basis I TruncatedProbeMenu.Base R)
def CanonicalWords {N:Net R} (H:Frozen S N) (k:ℕ):Prop:=∀p:ℕ,∀t:H.Point,∀j:H.Probe,∀β:H.Choice p t,∀g:Fin 64,
  (2:NativeWords.Word R (H.index p t+1))^k∣NativeWords.reduce R (H.index p t+1) (NativePublicTerminal.lift D H basis p t j β g)
private theorem of_child {N:Net R} (H:Frozen S N) (k m:ℕ) (hm:k≤m)
    (each:∀p:ℕ,∀t:H.Point,∀j:H.Probe,∀β:H.Choice p t,∀g:Fin 64,
      (2:NativeWords.Word R (H.index p t+1))^m∣NativeWords.reduce R (H.index p t+1) (contraction (H.child D p t j β g))):
    CanonicalWords D basis H k:=by
  intro p t j β g
  rw [NativePublicTerminal.lift_word]
  exact (pow_dvd_pow _ hm).trans (each p t j β g)
namespace Scheduled.Source
set_option maxHeartbeats 900000
attribute [local irreducible] Source.numbering Source.rowWord Source.colWord Source.originalIso
  NativePublicTerminal.lift NativeShadow.Frozen.child NativeNetwork.contraction CanonicalWords
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X) (G:CNF X)
  (eq_:incidences s.F=incidences G)
  (nodes:Points s.dim_ s.depth_→Fin (NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t))
theorem canonical_groups:CanonicalWords D basis (s.certifiedFile (R:=R) G eq_ nodes sep)
    (SourceSchedule.physical s.level_/(4*64^2*2^s.dim_)):=by
  let T:=s.oldTables (R:=R) G
  refine of_child D basis (s.certifiedFile (R:=R) G eq_ nodes sep) _ (64^(s.dim_-1)*64^s.dim_*s.copies_)
    (Scheduled.weaker s.F s.D s.big ⟨0,s.active⟩) ?_
  exact SourceSeats.Boundary.read_posted (s.network T) (s.numbering T) (s.rowWord T) (s.colWord T) (s.labels T)
    s.active s.clock_room.1 s.clock_room.2.1 s.clock_room.2.2 nodes sep D (s.positive T) (s.originalIso G eq_)
end Scheduled.Source
end Paper7.OrdinaryMenuPublic.Boundary
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.canonical_groups
