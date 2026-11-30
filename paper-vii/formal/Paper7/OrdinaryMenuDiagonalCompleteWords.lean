import Paper7.OrdinaryMenuDiagonalPostedWindow
import Paper7.OrdinaryMenuCertifiedGroupMask

/-! The posted complete probe and the product of the posted zero-mode
children of the reflected layout recover exactly the same low output.
The other original layout on the very same CNF masks every posted word. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeMesh NativeShadow SourceSeats ModeLabels
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical BigOperators
set_option maxHeartbeats 600000
variable {X R S L:Type} [Fintype X] [CommRing R] [CommRing S] [CommRing L] [Algebra ℚ L] (H:Geometry X)
  (G:CNF X) (eq_:incidences H.shape=incidences G)
  (nodes:Points (H.k+2) H.depth_→Fin (H.mass_*(2^(H.k+2+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t)) (D:NativeShadow.Order S R L)
local notation "E₀" => H.exposedNative (R:=R) G eq_ nodes sep
def probeLow (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (h:ℕ) (within:h≤(E₀).index q H.meshOne+1):NativeWords.Word R h:=
  NativeFinite.down within (ProbeAccess.word D E₀ q H.meshOne j)
theorem probe_window (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (zero:D.coeff (nodes H.meshOne j)=0):
    H.probeLow G eq_ nodes sep D q j (H.k+2+1) (H.available (R:=R) G eq_ nodes sep q H.meshOne)=
      (Nat.card (model G):NativeWords.Word R (H.k+2+1)):=by
  rw [probeLow,ProbeAccess.word,NativeFinite.down_reduce,NativeShadow.local_eval]
  change NativeWords.reduce R _ (deformation (H.exposed G eq_).P (leftValue (H.exposed G eq_)) (rightValue (H.exposed G eq_))
    (weights (H.exposed G eq_).P (origin (H.k+2)+1) (D.coeff (nodes H.meshOne j))))=_
  rw [zero]
  exact H.exposed_probe G eq_ (D.coeff.comp D.base) (NativeWords.reduce R _) (NativeWords.two_zero R _)
theorem probe_parity (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)):
    H.probeLow G eq_ nodes sep D q j 1 (Nat.succ_le_succ (Nat.zero_le _))=(Nat.card (model G):NativeWords.Word R 1):=by
  rw [probeLow,ProbeAccess.word,NativeFinite.down_reduce,NativeShadow.local_eval]
  exact H.exposed_probe_parity G eq_ (D.coeff.comp D.base) (NativeWords.reduce R 1)
    (by simpa only [pow_one] using NativeWords.two_zero R 1) (D.coeff (nodes H.meshOne j))
variable [Algebra TruncatedProbeMenu.Base R] {I:Type} [Fintype I] (basis:Module.Basis I TruncatedProbeMenu.Base R)
theorem product_window (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (zero:D.coeff (nodes H.meshOne j)=0):
    (∏g:Fin 64,H.readLow G eq_ nodes sep D basis q j g (H.k+2+1) (H.available (R:=R) G eq_ nodes sep q H.meshOne))=
      (Nat.card (model G):NativeWords.Word R (H.k+2+1)):=by
  simp only [H.low_window G eq_ nodes sep D basis q j zero]
  classical simp
theorem product_parity (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)):
    (∏g:Fin 64,H.readLow G eq_ nodes sep D basis q j g 1 (Nat.succ_le_succ (Nat.zero_le _)))=
      (Nat.card (model G):NativeWords.Word R 1):=by
  simp only [H.low_parity G eq_ nodes sep D basis q j]
  classical simp
theorem masked_words:Boundary.CanonicalWords D basis (H.hiddenNative (R:=R) G eq_ nodes sep) (H.mass_/(16*64)):=by
  let F:=NumberedRoot.frozen H.owner H.row_ H.col_ (H.tensors (R:=R) G) H.ports (by omega:0<H.k+2)
    H.fit_ H.original_clock.1 H.original_clock.2.1 H.original_clock.2.2 nodes sep
  exact Boundary.CanonicalWords.transport D basis (H.iso_ G eq_) F (NumberedRoot.canonical_mask D basis
    H.owner H.row_ H.col_ (H.tensors G) H.ports (by omega) H.fit_ H.original_clock.1 H.original_clock.2.1 H.original_clock.2.2 nodes sep)
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.probe_window
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.probe_parity
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.product_window
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.product_parity
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.masked_words
