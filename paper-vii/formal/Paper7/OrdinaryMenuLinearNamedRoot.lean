import Paper7.OrdinaryMenuLinearNamedSource
import Paper7.OrdinaryMenuOrdinalNativeWords
import Paper7.OrdinaryMenuCertifiedGroupMask

/-! Every signed-original formula in the linear construction has its
own actual certified root on the literal appended file. Its declared
native representatives satisfy the simultaneous group bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LinearSource
open SourceSeats SourceFormula SourceHost CNFCloning OrdinaryPermissions DefinitionalCNF ModeLabels
open OrdinaryMenuCore.Padded Boundary.Scheduled NativeNetwork NativePackets NativeMesh NativeShadow
open scoped Classical
set_option maxHeartbeats 850000
variable {X R S L:Type} [Fintype X] [DecidableEq X] [CommRing R] [CommRing S] [CommRing L]
  [Algebra ℚ L] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)
abbrev net:=LiteralPorts.literal (R:=R) s.F G s.rows s.cols (order s).name
theorem root_room:0<s.depth_ ∧ s.depth_≤s.dim_ ∧ s.depth_≤Observations.mass s.dim_ (blocks s):=by
  have room:=s.clock_room
  rw [s.packed_mass] at room
  rw [mass_eq]
  exact room
variable (nodes:Points s.dim_ s.depth_→Fin (Observations.mass s.dim_ (blocks s)*(2^(s.dim_+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t))
def sourceRoot:=NumberedRoot.frozen (sideOwner s.F) s.rows s.cols (s.oldTables (R:=R) G) s.ports s.active
  (quarter_fits s) (root_room s).1 (root_room s).2.1 (root_room s).2.2 nodes sep
def signedRoot:Frozen S (net (R:=R) s G):=NativeRename.certified (LiteralPorts.actual s.F G s.rows s.cols (order s).name eq_)
  (sourceRoot (R:=R) s G nodes sep)
theorem declared (p:ℕ) (t:Points s.dim_ s.depth_):8*SourceSchedule.physical s.level_<
    (signedRoot (R:=R) s G eq_ nodes sep).index p t+1:=by
  rw [←mass_eq s]
  exact (signedRoot (R:=R) s G eq_ nodes sep).declared_width p t
include eq_ in
theorem literal_origin:contraction (net (R:=R) s G)=(Nat.card (model G):R):=by
  have inc:=OrdinaryMenuThreshold.joined_shape (A:=s.F) (A':=G) eq_ (show incidences (unitRows (signs s))=incidences (unitRows (signs s)) from rfl)
  exact (OrdinaryMenuPermission.value (A:=R) (file s s.F) (file s G) inc).trans
    (congrArg (Nat.cast:ℕ→R) (models s G))
variable (D:NativeShadow.Order S R L)
theorem probe_word (p:ℕ) (t:Points s.dim_ s.depth_) (j:Fin (Observations.mass s.dim_ (blocks s)*(2^(s.dim_+1)-1)+1)):
    let Z:=signedRoot (R:=R) s G eq_ nodes sep
    (2:NativeWords.Word R (Z.index p t+1))^(SourceSchedule.physical s.level_/16)∣ProbeAccess.word D Z p t j:=by
  let Z:=signedRoot (R:=R) s G eq_ nodes sep
  let i:Fin s.dim_:=⟨_,t.property.2.trans_le (root_room s).2.1⟩
  let ρ:=NativeWords.reduce R (Z.index p t+1)
  have source:=divides s G eq_ (D.coeff.comp D.base)
    (.probe i t.val (NativeShadow.active t) (D.coeff (nodes t j)))
  change (2:R)^(Observations.mass s.dim_ (blocks s)/16)∣_ at source
  rw [mass_eq] at source
  have mapped:=map_dvd ρ source
  simpa only [map_pow,map_ofNat] using (show ρ ((2:R)^(SourceSchedule.physical s.level_/16))∣
    ProbeAccess.word D Z p t j from by rw [ProbeAccess.word,NativeShadow.local_eval];exact mapped)
variable [Algebra TruncatedProbeMenu.Base R] {I:Type} [Fintype I] (basis:Module.Basis I TruncatedProbeMenu.Base R)
theorem canonical_groups:Boundary.CanonicalWords D basis (signedRoot (R:=R) s G eq_ nodes sep) (SourceSchedule.physical s.level_/(16*64)):=by
  rw [←mass_eq s]
  exact Boundary.CanonicalWords.transport D basis (LiteralPorts.actual s.F G s.rows s.cols (order s).name eq_)
    (sourceRoot (R:=R) s G nodes sep) (NumberedRoot.canonical_mask D basis (sideOwner s.F) s.rows s.cols
      (s.oldTables G) s.ports s.active (quarter_fits s) (root_room s).1 (root_room s).2.1 (root_room s).2.2 nodes sep)
end Paper7.OrdinaryMenuPublic.LinearSource
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.signedRoot
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.literal_origin
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.probe_word
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.canonical_groups
