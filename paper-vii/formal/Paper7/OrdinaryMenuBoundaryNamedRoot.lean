import Paper7.OrdinaryMenuBoundaryNamedCNF
import Paper7.OrdinaryMenuCertifiedRename
import Paper7.OrdinaryMenuDeclaredDigits

/-! The positive-only root on the original literal file uses the active
source clock, all named source probes and the actual native precision.
Its exact undeformed value includes every declared old variable. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open SourceSeats SourceHost SourceFormula CNFCloning DefinitionalCNF OrdinaryPermissions
open OrdinaryMenuThreshold.CountSchedule OrdinaryMenuCore.Padded NativeNetwork NativePackets NativeRename
open NativeMesh NativeShadow
open scoped Classical
variable {X R S L:Type} [Fintype X] [DecidableEq X] [CommRing R] [CommRing S] [CommRing L]
  [Algebra ℚ L] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)

theorem source_mass:Fintype.card (s.network (s.oldTables (R:=R) G)).E=SourceSchedule.physical s.level_:=by
  have mass_:=SourceSchedule.wire_size (sideOwner s.F) s.rows s.cols (s.oldTables (R:=R) G) (b:=s.copies_) s.fits
  have exponent:(64^s.dim_)^2=SourceSchedule.classes s.level_:=by
    rw [←pow_mul,SourceSchedule.classes,Nat.mul_comm]
  rw [exponent] at mass_
  exact mass_.trans (SourceSchedule.actual_size (SourceSchedule.room s.big).2.1)
theorem wire_balance:Fintype.card (Position s.F×Bool)+2*s.addedOrder.n=SourceSchedule.physical s.level_:=by
  rw [s.addedOrder.length_eq]
  have count:=SourceSchedule.wire_additions (sideOwner s.F) s.rows s.cols (s.oldTables (R:=ℤ) s.F) (b:=s.copies_)
  exact count.symm.trans (s.source_mass (R:=ℤ) s.F)
include eq_ in
theorem literal_balance:size (s.originalFile G)+Fintype.card (Position s.F×Bool)=
    SourceSchedule.physical s.level_+size s.F:=by
  rw [s.original_size G eq_,←s.wire_balance]
  omega
include eq_ in
theorem literal_bounds:
    2^(s.level_-1)<size (s.originalFile G) ∧ size (s.originalFile G)≤2^s.level_ ∧
      size (s.originalFile G)≤2*SourceSchedule.physical s.level_ ∧
      SourceSchedule.physical s.level_≤2*size (s.originalFile G):=by
  have balance:=s.literal_balance G eq_
  have volume:48*(size s.F+Fintype.card (Position s.F×Bool)+2)≤SourceSchedule.physical s.level_:=
    SourceSchedule.volume _ _
  have positive:1<size (s.originalFile G):=by omega
  have lower:=Nat.pow_pred_clog_lt_self (by decide:1<2) positive
  have upper:=Nat.le_pow_clog (by decide:1<2) (size (s.originalFile G))
  rw [s.original_clock G eq_] at lower upper
  exact ⟨lower,upper,by omega,by omega⟩
include eq_ in
theorem exact_contraction:contraction (s.physicalNet (R:=R) G)=(Nat.card (OrdinaryPermissions.model G):R):=by
  have result:=OrdinaryMenuPermission.value (A:=R) (s.originalFile s.F) (s.originalFile G) (s.original_incidence G eq_)
  exact result.trans (congrArg (Nat.cast:ℕ→R) (s.original_models G))
abbrev sourcePackets:=full s.dim_ (pages s.dim_ 64 s.copies_)
theorem packed_mass:NativePackets.wires s.sourcePackets=SourceSchedule.physical s.level_:=by
  let F:=s.chart (s.oldTables (R:=ℤ) s.F)
  exact (NativeNetwork.wire_count F).trans (s.source_mass (R:=ℤ) s.F)
abbrev depth_:=s.level_/131072
theorem clock_room:0<s.depth_ ∧ s.depth_≤s.dim_ ∧ s.depth_≤NativePackets.wires s.sourcePackets:=by
  have room:=s.active
  have large:6≤s.level_:=SourceSchedule.level_large
  have exp:s.level_-2<2^(s.level_-2):=Nat.lt_two_pow_self
  rw [s.packed_mass]
  change 0<s.level_/131072 ∧ s.level_/131072≤2*(s.level_/131072) ∧ s.level_/131072≤3*2^(s.level_-2)
  change 0<2*(s.level_/131072) at room
  omega

variable (nodes:Points s.dim_ s.depth_→Fin (NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t))
def certifiedFile:Frozen S (s.physicalNet (R:=R) G):=
  let T:=s.oldTables (R:=R) G
  certified (s.originalIso G eq_) (SourceSeats.root (s.network T) (s.numbering T) (s.rowWord T) (s.colWord T)
    (s.labels T) s.active s.clock_room.1 s.clock_room.2.1 s.clock_room.2.2 nodes sep)
theorem certified_packing:(s.certifiedFile (R:=R) G eq_ nodes sep).F=s.originalPacking (R:=R) G eq_:=rfl
theorem actual_width (p:ℕ) (t:(s.certifiedFile (R:=R) G eq_ nodes sep).Point):
    8*SourceSchedule.physical s.level_<(s.certifiedFile (R:=R) G eq_ nodes sep).index p t+1:=by
  rw [←s.packed_mass]
  exact (s.certifiedFile (R:=R) G eq_ nodes sep).declared_width p t
variable (D:NativeShadow.Order S R L)
theorem probe_word (p:ℕ) (t:(s.certifiedFile (R:=R) G eq_ nodes sep).Point)
    (j:(s.certifiedFile (R:=R) G eq_ nodes sep).Probe):
    let H:=s.certifiedFile (R:=R) G eq_ nodes sep
    (2:NativeWords.Word R (H.index p t+1))^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣ProbeAccess.word D H p t j:=by
  let H:=s.certifiedFile (R:=R) G eq_ nodes sep
  let i:Fin s.dim_:=⟨_,t.property.2.trans_le s.clock_room.2.1⟩
  let π:=NativeWords.reduce R (H.index p t+1)
  have mask:=s.physical_probe G eq_ (D.coeff.comp D.base) i t.val (NativeShadow.active t) (D.coeff (nodes t j))
  have mapped:=map_dvd π mask
  simpa only [map_pow,map_ofNat] using (show π ((2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_)))∣
    ProbeAccess.word D H p t j from by
      rw [ProbeAccess.word,NativeShadow.local_eval]
      exact mapped)
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.literal_bounds
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.exact_contraction
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.certifiedFile
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.probe_word
