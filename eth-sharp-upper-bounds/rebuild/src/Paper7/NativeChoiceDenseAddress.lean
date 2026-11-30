import Paper7.NativeChoiceAcceptance
import Mathlib.Logic.Equiv.Fin.Basic

/-! Flatten the actual rectangular exponent bank without changing
any original dependent target or inserting a free encoding choice. -/
namespace Paper7.NativeChoiceFrequency
open NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows

def denseFlat {B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K) (p:Fin B) (g:Fin groups) (j:ℕ):ℕ:=
  if hj:j<2^(d+1)*K then
    let pair:Fin (2^(d+1))×Fin K:=finProdFinEquiv.symm ⟨j,hj⟩
    NativeOriginalSourceFactors.dense β p g pair.1 pair.2
  else 0

theorem rectangle_bound (R K:ℕ) (r:Fin R) (k:Fin K):r.val*K+k.val<R*K:=by
  have mul:=Nat.mul_le_mul_right K (show r.val+1≤R by have:=r.isLt;omega)
  rw [Nat.add_mul,Nat.one_mul] at mul
  have:=k.isLt
  omega

theorem flat_at {B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K)
    (p:Fin B) (g:Fin groups) (r:Tile d) (k:Fin K):
    denseFlat β p g (r.val*K+k.val)=NativeOriginalSourceFactors.dense β p g r k:=by
  rw [denseFlat,dif_pos (rectangle_bound _ _ r k)]
  have num:(⟨r.val*K+k.val,rectangle_bound _ _ r k⟩:Fin (2^(d+1)*K))=finProdFinEquiv (r,k):=by
    apply Fin.ext
    change r.val*K+k.val=k.val+K*r.val
    ring
  have same:(finProdFinEquiv.symm ⟨r.val*K+k.val,rectangle_bound _ _ r k⟩:Fin (2^(d+1))×Fin K)=(r,k):=
    (congrArg finProdFinEquiv.symm num).trans (finProdFinEquiv.symm_apply_apply (r,k))
  rw [same]

theorem flat_iff {M B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K)
    (p:Fin B) (g:Fin groups) (codes:Fin M→ℕ):
    (∀j:Fin (2^(d+1)*K),denseFlat β p g j.val=count codes (j.val+1)) ↔
      ∀(r:Tile d) (k:Fin K),count codes (NativePublicChoice.code K r.val k.val)=
        NativeOriginalSourceFactors.dense β p g r k:=by
  constructor
  · intro h r k
    have at_:=h ⟨r.val*K+k.val,rectangle_bound _ _ r k⟩
    rw [flat_at] at at_
    have code:NativePublicChoice.code K r.val k.val=r.val*K+k.val+1:=by unfold NativePublicChoice.code;omega
    rw [code]
    exact at_.symm
  · intro h j
    obtain ⟨r,k,eq⟩:=flat_codes (2^(d+1)) K j.val j.isLt
    have at_:=h r k
    rw [eq,flat_at]
    have code:NativePublicChoice.code K r.val k.val=r.val*K+k.val+1:=by unfold NativePublicChoice.code;omega
    rw [code] at at_
    exact at_.symm

#print axioms flat_at
#print axioms flat_iff
end Paper7.NativeChoiceFrequency
