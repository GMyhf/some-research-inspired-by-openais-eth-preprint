import Paper7.OrdinaryMenuDiagonalLiteralClock
import Paper7.OrdinaryMenuNativeZeroAddress

/-! Read the actual posted true zero-mode child of the exposing kernel.
Every retained interpolation point exposes the correct parity. A listed
zero point gives the full a+1 digits at the same real node t=1. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeMesh NativePole NativeShadow SourceSeats ModeLabels
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical
set_option maxHeartbeats 650000
variable {X R S L:Type} [Fintype X] [CommRing R] [CommRing S] [CommRing L] [Algebra ℚ L] (H:Geometry X)
  (G:CNF X) (eq_:incidences H.shape=incidences G)
  (nodes:Points (H.k+2) H.depth_→Fin (H.mass_*(2^(H.k+2+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t)) (D:NativeShadow.Order S R L)
private def groupAt (t:FinitePrecision.Word (H.k+2+1)) (z:R) (n:ℕ) (g:Fin 64) (i:Fin (H.k+2)):R:=
  contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z (H.exposed G eq_) (H.exposingOwners G eq_ i)
    (ZeroMode.empty (symbols i) i.val n) g)
local notation "E₀" => H.exposedNative (R:=R) G eq_ nodes sep
private theorem one_group (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (g:Fin 64):
    (E₀).integralZero D q H.meshOne j g=
      groupAt H G eq_ H.meshOne.val (D.coeff (nodes H.meshOne j)) ((E₀).index q H.meshOne) g 0:=by
  let i:Fin (H.k+2):=⟨_,H.meshOne.property.2.trans_le H.original_clock.2.1⟩
  have equiv:i=0:=Fin.ext H.one_level
  exact congrArg (groupAt H G eq_ H.meshOne.val (D.coeff (nodes H.meshOne j)) ((E₀).index q H.meshOne) g) equiv
variable [Algebra TruncatedProbeMenu.Base R] {I:Type} [Fintype I] (basis:Module.Basis I TruncatedProbeMenu.Base R)
def readLow (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (g:Fin 64) (h:ℕ) (within:h≤(E₀).index q H.meshOne+1):NativeWords.Word R h:=
  NativeFinite.down within (NativeWords.reduce R ((E₀).index q H.meshOne+1) (NativePublicTerminal.lift D E₀ basis
    q H.meshOne j ((E₀).zeroChoice q H.meshOne) g))
theorem low_window (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (zero:D.coeff (nodes H.meshOne j)=0) (g:Fin 64):
    H.readLow G eq_ nodes sep D basis q j g (H.k+2+1) (H.available (R:=R) G eq_ nodes sep q H.meshOne)=
      if g=γ H.k 0 then (Nat.card (model G):NativeWords.Word R (H.k+2+1)) else 1:=by
  unfold readLow
  rw [NativeShadow.Frozen.canonical_zero,one_group,zero]
  exact H.exposed_child G eq_ (D.coeff.comp D.base) (NativeWords.reduce R (H.k+2+1)) _ g (NativeWords.two_zero R _)
theorem low_parity (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (g:Fin 64):
    H.readLow G eq_ nodes sep D basis q j g 1 (Nat.succ_le_succ (Nat.zero_le _))=
      if g=γ H.k 0 then (Nat.card (model G):NativeWords.Word R 1) else 1:=by
  unfold readLow
  rw [NativeShadow.Frozen.canonical_zero,one_group]
  exact H.exposed_parity G eq_ (D.coeff.comp D.base) (NativeWords.reduce R 1) _ g
    (by simpa only [pow_one] using NativeWords.two_zero R 1) (D.coeff (nodes H.meshOne j))
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.low_window
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.low_parity
