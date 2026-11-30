import Paper7.NativeMersenneModeAddress
import Paper7.NativeMersenneLocalInput
import Paper7.NativeMersenneFirstRows
import Paper7.FinitePrecisionSelectedPacket

/-! The actual original row and column bits, their coefficient in the
selected group, and the source powers in every group of this packet. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket NativePacketSum MvPolynomial
open scoped BigOperators

def physicalPins (a k:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups):PBits ((fullSheet a B).tile s 0) p g:=
  if s p false=s p true then (fun _=>false,fun _=>false) else
  (fun i=>if g=s p true then decide ((rowSlots a s p g i).val.val/2<k) else
    if g=s p false then decide (rootPoint a=localAddress a s p g i) else false,sourceBit a s p g)

theorem printed_target (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (hk:k≤2^a/2) (s:Symbols B groups)
    (p:Fin B) (cross:s p false≠s p true) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):
    coeff (chosenAddress s room β p (s p true))
      (rowPolynomial ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) p (s p true) (physicalPins a k s p (s p true)))=
    rowSum (labelFor (β ⟨p,cross⟩)) (fun i b=>mode (origin a) (rootPoint a) (rowAnchor a i.val) 2 b.val (1:R)):=by
  classical
  let L:=(fullSheet a B).tile s 0;let g:=s p true
  let E:Fin (2^a/2)≃Fin (L.rows p g):=parityRows a positive s p cross false
  have loc x:localVal L s (rootPoint a) (1:R) p g (E x) (sourceBit a s p g)=0:=no_local R a s p g cross.symm (E x) _
  have slot x:(rowSlots a s p g (E x)).val.val=2*x.val:= (parity_position a positive s p cross false x).trans (Nat.add_zero _)
  have pin x:(physicalPins a k s p g).1 (E x)=decide (x.val<k):=by
    simp only [physicalPins,if_neg cross,show g=s p true from rfl,if_true]
    rw [slot,Nat.mul_div_cancel_left _ (by decide:0<2)]
  have xb:(physicalPins a k s p g).2=sourceBit a s p g:=by rw [physicalPins,if_neg cross]
  rw [chosen_at s room β p cross,rowPolynomial,←Equiv.prod_comp E]
  change coeff _ (∏x,literal ((physicalPins a k s p g).1 (E x)) (affine (localVal L s (rootPoint a) (1:R) p g (E x) (physicalPins a k s p g).2)
    (targetCoeff L s positive (rootPoint a) (1:R) p g (E x))))=_
  simp only [pin,xb,loc]
  rw [selected_original_rows hk]
  congr 1;funext i b
  exact actual_mode R a positive s p g (E (i.castLE hk)) i.val b.val (slot (i.castLE hk))

theorem real_powers (R:Type) [CommRing R] (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (room:2*k≤n)
    (β:Picked s→AddressOf (Fin (2*k)) k) (p:Fin B) (g:Fin groups):
    sourcePowers ((fullSheet a B).tile s 0) (R:=R) s (chosenAddress s room β) p g (physicalPins a k s p g)=1:=by
  classical
  unfold sourcePowers;apply Finset.prod_eq_one;intro h _;apply Finset.prod_eq_one;intro v _
  split
  next src_ =>
    by_cases cross:s p false≠s p true
    · by_cases eq_:h=s p true
      · subst h;have r:=only_tile s p v
        rw [r,source_zero] at src_;subst g
        rw [r,physicalPins,if_neg cross,source_moment R a ha s p _,one_pow]
      · rw [other_at s room β p h eq_,Finsupp.zero_apply,pow_zero]
    · rw [fixed_zero s room β p (not_ne_iff.mp cross),Finsupp.zero_apply,pow_zero]
  next=>rfl

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.printed_target
#print axioms Paper7.NativeMersenne.real_powers
