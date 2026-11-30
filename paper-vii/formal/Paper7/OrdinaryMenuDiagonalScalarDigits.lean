import Paper7.OrdinaryMenuDiagonalMaskBit
import Paper7.AlgebraNativeScalarWord
import Paper7.FinitePrecisionEffective

/-! Read the actual constant U,V coordinate at its full nominal
posted width. The ordinary integer bit and the reflected digit window
use precisely the original monic extension and jet power basis. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeMesh NativeShadow NativeFinite NativeOrder TruncatedProbeMenu
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical Polynomial
variable {X:Type} [Fintype X] (H:Geometry X) (G:CNF X) (eq_:incidences H.shape=incidences G)
  {f:Polynomial Base} (hf:f.Monic) (hd:0<f.natDegree) {ell:ℕ} (hl:0<ell)
  (nodes:Points (H.k+2) H.depth_→Fin (H.mass_*(2^(H.k+2+1)-1)+1)→Coeff f ell)
  (sep:∀t,NativeProbes.Separated (nodes t))
local notation "frame₀" => H.exposedNative (R:=Coeff f ell) G eq_ nodes sep
local notation "basis₀" => twoBasis hf hd ell
local notation "order₀" => numericOrder hf hd ell

def constantWord (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (g:Fin 64):
    FinitePrecision.Word ((frame₀).index q H.meshOne+1):=
  coord basis₀ _ (NativeWords.reduce (Coeff f ell) _ (NativePublicTerminal.lift order₀ frame₀ basis₀
    q H.meshOne j ((frame₀).zeroChoice q H.meshOne) g)) (⟨0,hd⟩,⟨0,hl⟩)

private theorem nat_coord (h n:ℕ):coord basis₀ h (n:NativeWords.Word (Coeff f ell) h) (⟨0,hd⟩,⟨0,hl⟩)=
    (n:FinitePrecision.Word h):=by simpa only [map_natCast] using scalar_word hf hd hl n h

private theorem project (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (g:Fin 64) (h n:ℕ)
    (within:h≤(frame₀).index q H.meshOne+1) (value:H.readLow G eq_ nodes sep order₀ basis₀ q j g h within=n):
    FinitePrecision.narrow within (H.constantWord G eq_ hf hd hl nodes sep q j g)=(n:FinitePrecision.Word h):=by
  apply (NativeFinite.down_coord basis₀ within _ (⟨0,hd⟩,⟨0,hl⟩)).symm.trans
  change coord basis₀ h (H.readLow G eq_ nodes sep order₀ basis₀ q j g h within) (⟨0,hd⟩,⟨0,hl⟩)=_
  rw [value,nat_coord hf hd hl]

private theorem digit {w h n:ℕ} (x:FinitePrecision.Word w) (le:h≤w)
    (value:FinitePrecision.narrow le x=(n:FinitePrecision.Word h)) (i:Fin h):
    x.val.testBit i.val=n.testBit i.val:=by
  rw [EffectivePrecision.narrow_val] at value
  have same:((x.val:FinitePrecision.Word h).val)=(n:FinitePrecision.Word h).val:=
    congrArg (fun z:FinitePrecision.Word h=>z.val) value
  simp only [ZMod.val_natCast] at same
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using
    congrArg (fun v:ℕ=>v.testBit i.val) same

theorem firstDigit (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)):
    (H.constantWord G eq_ hf hd hl nodes sep q j (γ H.k 0)).val.testBit 0=(Nat.card (model G)).testBit 0:=by
  have val_:H.readLow G eq_ nodes sep order₀ basis₀ q j (γ H.k 0) 1 (Nat.succ_le_succ (Nat.zero_le _))=
      (Nat.card (model G):NativeWords.Word (Coeff f ell) 1):=
    (H.low_parity G eq_ nodes sep order₀ basis₀ q j (γ H.k 0)).trans (if_pos rfl)
  exact digit _ _ (project H G eq_ hf hd hl nodes sep q j _ 1 _ _ val_) (0:Fin 1)

theorem lowDigits (q:ℕ) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)) (zero:nodes H.meshOne j=0) (i:Fin (H.k+2+1)):
    (H.constantWord G eq_ hf hd hl nodes sep q j (γ H.k 0)).val.testBit i.val=(Nat.card (model G)).testBit i.val:=by
  have val_:= (H.low_window G eq_ nodes sep order₀ basis₀ q j zero (γ H.k 0)).trans (if_pos rfl)
  exact digit _ _ (project H G eq_ hf hd hl nodes sep q j _ _ _ _ val_) i
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.firstDigit
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.lowDigits
