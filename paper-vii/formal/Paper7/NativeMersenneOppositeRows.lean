import Paper7.NativeMersenneOriginalRows
import Paper7.NativeMersenneWords

/-! The remaining groups in the very same original packet recurrence.
The other side reads its true local kernel; empty and unselected groups
return their literal constant one. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket NativePacketSum MvPolynomial
open scoped BigOperators

theorem constant_literal {Z R:Type} [Fintype Z] [CommRing R] (b:Bool) (v:R) (c:Z→R):
    constantCoeff (literal b (affine v c))=if b then v else 1-v:=by
  cases b <;>simp [literal,affine]

theorem constant_rows {R:Type} [CommRing R] {D:Layout a B} (L:TileMap D d groups) (s:Symbols B groups) (sm:d<a)
    (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (bits:PBits L p g):
    coeff 0 (rowPolynomial (n:=n) L s sm t z p g bits)=∏i,if bits.1 i then localVal L s t z p g i bits.2 else 1-localVal L s t z p g i bits.2:=by
  change constantCoeff (rowPolynomial (n:=n) L s sm t z p g bits)=_
  rw [rowPolynomial,map_prod];apply Finset.prod_congr rfl;intro i _;exact constant_literal .. 

theorem opposite_rows (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (two:2<2^a) (s:Symbols B groups)
    (p:Fin B) (cross:s p false≠s p true) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):
    coeff (chosenAddress s room β p (s p false))
      (rowPolynomial ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) p (s p false) (physicalPins a k s p (s p false)))=
    ∏i:Fin (2^a/2),fixedPin R (origin a) (rootPoint a) (otherColumn a i.val):=by
  classical
  let g:=s p false;let L:=(fullSheet a B).tile s 0
  let E:Fin (2^a/2)≃Fin (L.rows p g):=parityRows a positive s p cross true
  have dx (i:Fin (2^a/2)):localAddress a s p g (E i)=otherColumn a i.val:=by
    have e: (rowSlots a s p g (E i)).val.val=2*i.val+1:=parity_position a positive s p cross true i
    unfold localAddress otherColumn;rw [e]
  rw [other_at s room β p g cross,constant_rows,←Equiv.prod_comp E]
  apply Finset.prod_congr rfl;intro i _
  change (if (physicalPins a k s p g).1 (E i) then localVal L s (rootPoint a) (1:R) p g (E i) (physicalPins a k s p g).2
    else 1-localVal L s (rootPoint a) (1:R) p g (E i) (physicalPins a k s p g).2)=_
  have pin:(physicalPins a k s p g).1 (E i)=decide (rootPoint a=localAddress a s p g (E i)):=by
    simp only [physicalPins,if_neg cross,show g=s p false from rfl,if_true]
  have xb:(physicalPins a k s p g).2=sourceBit a s p g:=by rw [physicalPins,if_neg cross]
  rw [pin,xb,original_local R a two s p (E i) (rootPoint a),dx];simp [fixedPin]

theorem unlit_rows (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (s:Symbols B groups)
    (p:Fin B) (g:Fin groups) (cross:s p false≠s p true) (not_hi:g≠s p true) (not_lo:g≠s p false)
    (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):
    coeff (chosenAddress s room β p g)
      (rowPolynomial ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) p g (physicalPins a k s p g))=1:=by
  rw [other_at s room β p g not_hi,constant_rows]
  apply Finset.prod_eq_one;intro i _
  simp only [physicalPins,if_neg cross,if_neg not_hi,if_neg not_lo,Bool.false_eq_true,if_false,
    no_local R a s p g not_lo i (rootPoint a),sub_zero]

theorem blank_local {R:Type} [CommRing R] {D:Layout a B} (L:TileMap D d groups) (s:Symbols B groups)
    (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)):
    localVal L s t z p g i (fun _=>false)=0:=by simp [localVal,tileValue,bitR]

theorem blank_rows (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (s:Symbols B groups)
    (p:Fin B) (g:Fin groups) (same:s p false=s p true) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):
    coeff (chosenAddress s room β p g)
      (rowPolynomial ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) p g (physicalPins a k s p g))=1:=by
  rw [fixed_zero s room β p same,constant_rows];simp [physicalPins,same,blank_local]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.opposite_rows
#print axioms Paper7.NativeMersenne.blank_rows
