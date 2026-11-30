import Paper7.AlgebraPermissionRightPrice
import Paper7.AlgebraPermissionRightFile

/-! Recover from the actual complete right-endpoint deformation,
with its own full column exponent. Both scopes use the same signed
ordinary output mechanism and the same source variables. -/
namespace Paper7.PermissionRightWhole
open DefinitionalCNF CNFCloning SourceFormula SourceSeats PermissionUniversalLayout
  NativeNetwork NativePackets NativeTiles NativeCauchy ExposedOrdinary MeshRatio SubdivisionSpin FinitePrecision
  PermissionUniversalLocal
open scoped BigOperators Classical
noncomputable section
variable {V:Type} [Fintype V] (F:CNF V) {k b:ℕ} (γ:SourceSeats.Word (k+2) 64) (copies:Position F×Bool↪Copies b) (p:ℕ)
local notation "M" => Fintype.card (Seat (k+2) 64 b)
local notation "h" => Fintype.card (Position F)
local notation "T" => PermissionUniversalWord.old F p
local notation "L" => packing γ copies (sideOwner F) T
local notation "f₀" => PermissionUniversalSoft.soft (PermissionUniversalSoft.formula F) (PermissionUniversalSoft.edge (PermissionUniversalRight.coeff (k+2)))
abbrev probe:FinitePrecision.Word p:=deformation (L).P (leftValue L) (rightValue L) (weights (L).P (last (k+2+1)) 0)

theorem nominal:probe F γ copies p=(((2:ℤ)^(M/2-h)*f₀:ℤ):FinitePrecision.Word p):=by
  have zero:(2:FinitePrecision.Word p)^p=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^p))
  have nil:(2:FinitePrecision.Word p)^(p+1)=0:=by rw [pow_succ,zero,zero_mul]
  rw [probe,PermissionUniversalReturn.full γ copies (sideOwner F) T (TruncatedProbeMenu.reduce p) nil,
    PermissionRightPrice.total γ copies (sideOwner F) T]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  let φ:=Int.castRingHom (FinitePrecision.Word p)
  change (2:FinitePrecision.Word p)^_ * _=(2:FinitePrecision.Word p)^_ * φ _
  congr 1;rw [PermissionUniversalSoft.mapped]
  apply congrArg₂ PermissionUniversalSoft.soft
  · funext z;simp [PermissionUniversalLocal.weights,PermissionUniversalWord.old,PermissionUniversalSoft.formula,φ]
  · funext a b;exact (PermissionUniversalSoft.maps φ _ a b).symm

def shift (full:Bool):ℕ:=if full then M/2-h else M/128-h
def value (full:Bool) (rank:ℕ):FinitePrecision.Word p:=
  if full then probe F γ copies p else PermissionUniversalWord.child F γ copies rank p
theorem value_ (full:Bool) (rank:ℕ):
    value F γ copies p full rank=(((2:ℤ)^(shift F (k:=k) (b:=b) full)*f₀:ℤ):FinitePrecision.Word p):=by
  cases full with
  | true=>exact nominal F γ copies p
  | false=>
    rw [value,if_neg (by decide),PermissionUniversalWord.nominal]
    have K:PermissionUniversalWord.power F γ copies p=M/128-h:=by
      exact (PermissionRightPrice.exact_ γ copies (sideOwner F) T (γ 0)).trans (by simp)
    rw [K];rfl

theorem reading [DecidableEq V] (full:Bool) (rank:ℕ) (used:Function.Surjective (owner F)) (positive:0<M)
    (high:8*M<p) (fit:Fintype.card V+1≤2^(k+2)):
    let K:=shift F (k:=k) (b:=b) full
    let x:=value F γ copies p full rank
    K<p ∧ 2*x.valMinAbs.natAbs<2^p ∧
    PermissionUniversalDecode.read (k+2) K p x=(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  let K:=shift F (k:=k) (b:=b) full
  have bound:2*K≤M:=by dsimp only [K,shift];split <;> omega
  have pkt:=PermissionUniversalSize.packets γ copies
  have mag:=PermissionUniversalHeight.signed_height (k+2) K M _ (PermissionUniversalFormula.boolean_rows F used) bound pkt (by omega) positive
  have gap:2^(4*M+1)≤2^p:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at gap
  have small:2*((2:ℤ)^K*f₀).natAbs<2^p:=by omega
  dsimp only;rw [value_ F γ copies p full rank]
  exact ⟨by change K<p;omega,by rw [PermissionUniversalDecode.center _ small];exact small,
    PermissionUniversalFormula.original F used (k+2) K M p bound pkt (by omega) positive high fit⟩

#print axioms nominal
#print axioms reading
end
end Paper7.PermissionRightWhole
