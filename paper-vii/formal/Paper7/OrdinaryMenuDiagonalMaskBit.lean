import Paper7.OrdinaryMenuDiagonalCompleteWords
import Paper7.OrdinaryMenuDiagonalCellCertificate

/-! Every posted group and complete probe of the hiding layout has the
zero bit, while the reflected designated group of exactly this file has
the original model-count parity. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeMesh NativeShadow SourceSeats ModeLabels
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical
variable {X R S L:Type} [Fintype X] [CommRing R] [CommRing S] [CommRing L] [Algebra ℚ L]
  (H:Geometry X) (G:CNF X) (eq_:incidences H.shape=incidences G)
  (nodes:Points (H.k+2) H.depth_→Fin (H.mass_*(2^(H.k+2+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t)) (D:NativeShadow.Order S R L)
theorem hidden_positive:0<H.mass_/(16*64):=by
  have active_:=H.original_clock.1
  change 0<H.lam_/131072 at active_
  have power_:2^10≤2^(H.lam_-2):=Nat.pow_le_pow_right (by decide) (by omega)
  rw [H.wire_total]
  change 0<(3*2^(H.lam_-2))/(16*64)
  exact Nat.div_pos (by norm_num at power_ ⊢;omega) (by decide)
private theorem narrow_zero {A:Type} [CommRing A] {w k:ℕ} (room:1≤w) (pos:0<k)
    {x:NativeWords.Word A w} (divides:(2:NativeWords.Word A w)^k∣x):NativeFinite.down room x=0:=by
  obtain ⟨y,rfl⟩:=divides
  have two:(2:NativeWords.Word A 1)=0:=by simpa only [pow_one] using NativeWords.two_zero A 1
  rw [map_mul,map_pow,map_ofNat,two,zero_pow pos.ne',zero_mul]
variable [Algebra TruncatedProbeMenu.Base R] {I:Type} [Fintype I] (basis:Module.Basis I TruncatedProbeMenu.Base R)
local notation "hidden₀" => H.hiddenNative (R:=R) G eq_ nodes sep
theorem every_group_bit (q:ℕ) (t:(hidden₀).Point) (j:(hidden₀).Probe) (β:(hidden₀).Choice q t) (g:Fin 64):
    NativeFinite.down (Nat.succ_le_succ (Nat.zero_le _))
      (NativeWords.reduce R ((hidden₀).index q t+1) (NativePublicTerminal.lift D hidden₀ basis q t j β g))=0:=
  narrow_zero _ H.hidden_positive (H.masked_words G eq_ nodes sep D basis q t j β g)
omit [Algebra TruncatedProbeMenu.Base R] in
theorem every_probe_bit (q:ℕ) (t:(hidden₀).Point) (j:(hidden₀).Probe):
    NativeFinite.down (Nat.succ_le_succ (Nat.zero_le _)) (ProbeAccess.word D hidden₀ q t j)=0:=by
  let i:Fin (H.k+2):=⟨_,t.property.2.trans_le H.original_clock.2.1⟩
  have pos:0<H.mass_/16:=H.hidden_positive.trans_le (Nat.div_le_div_left (by decide:16≤16*64) (by decide))
  rw [ProbeAccess.word,NativeFinite.down_reduce,NativeShadow.local_eval,NativeWords.zero_iff]
  exact (pow_dvd_pow (2:R) pos).trans (H.hidden_probe G eq_ (D.coeff.comp D.base) i t.val
    (D.coeff (nodes t j)) (NativeShadow.active t))
theorem compared_bits (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)):
    H.readLow G eq_ nodes sep D basis q j (γ H.k 0) 1 (Nat.succ_le_succ (Nat.zero_le _))=
        (Nat.card (model G):NativeWords.Word R 1) ∧
      NativeFinite.down (Nat.succ_le_succ (Nat.zero_le _)) (ProbeAccess.word D hidden₀ q H.meshOne j)=0:=by
  exact ⟨(H.low_parity G eq_ nodes sep D basis q j (γ H.k 0)).trans (if_pos rfl),H.every_probe_bit G eq_ nodes sep D q H.meshOne j⟩
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.every_group_bit
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.every_probe_bit
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.compared_bits
