import Paper7.FinitePrecisionMeshRatio

/-! The precise dyadic window at the two ordinary adjacent mesh
addresses. At an exact mesh point every targeted crossing vanishes
even before passing to a lower precision. -/

namespace Paper7.MeshRatio

open FinitePrecision NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
open scoped BigOperators

variable {a B d groups n:ℕ} {R:Type} [CommRing R]

theorem plus_one (φ:TruncatedProbeMenu.Base→+*R) (ha:0<a) (hp:(2:R)^(a+1)=0) :
    probe R (origin a) (origin a+1) (origin a+1) 0=1 := by
  let L: R:=(2:R)^a
  have twice : L*2=0:=(pow_succ (2:R) a).symm.trans hp
  have sq : L*L=0:=by
    change (2:R)^a*(2:R)^a=0
    rw [←pow_add]
    exact zero_dvd_iff.mp (hp ▸ pow_dvd_pow (2:R) (show a+1≤a+a by omega))
  have unit:(L-1)^2=1:=by linear_combination sq-twice
  have eq:=plus_equation φ ha
  push_cast at eq
  change (L-1)*probe R (origin a) (origin a+1) (origin a+1) 0=-(L+1) at eq
  have bound:(L-1)*probe R (origin a) (origin a+1) (origin a+1) 0=L-1:=by linear_combination eq-twice
  let v:=probe R (origin a) (origin a+1) (origin a+1) 0
  change v=1
  linear_combination (L-1)*bound-(v-1)*unit

def prev (a:ℕ):Word (a+1):=((2^a-1:ℕ):Word (a+1))

theorem prev_val : (prev a).val=2^a-1 := by
  rw [prev,ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [pow_succ];have q:=Nat.two_pow_pos a;omega)]

theorem prev_succ : prev a+1=origin a := by
  apply ZMod.val_injective
  rw [successor,prev_val,origin_val]
  · have q:=Nat.two_pow_pos a;omega
  · rw [prev_val,pow_succ];have q:=Nat.two_pow_pos a;omega

theorem prev_odd : oddDen (prev a) = -oddDen (origin a) := by
  have e:=odd_adjacent (prev a) (by rw [prev_val,pow_succ];have q:=Nat.two_pow_pos a;omega)
  rw [prev_succ,prev_val,Nat.cast_sub Nat.one_le_two_pow,Nat.cast_one] at e
  have factor:((2^(a+1):ℕ):ℤ)=((2^a:ℕ):ℤ)*2:=by rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  rw [factor] at e
  apply mul_left_cancel₀ (show ((2^a:ℕ):ℤ)≠0 by positivity)
  linear_combination e

theorem prev_diagonal (φ:TruncatedProbeMenu.Base→+*R) :
    probe R (origin a) (prev a) (prev a) 0 = -1 := by
  have unit:IsUnit (oddDen (origin a):R):=by simpa using (base_odd _ (denominator_odd_part (origin a))).map φ
  rw [diagonal,prev_odd,Int.cast_neg,mul_neg,Ring.inverse_mul_cancel _ unit]

theorem plus_node (ha:0<a) : node (origin a) (origin a+1)=1 := by
  have L:1<2^a:=Nat.one_lt_two_pow_iff.mpr (by omega)
  rw [node,gap,successor,origin_val,Nat.cast_add,Nat.cast_one];ring
  rw [origin_val,pow_succ];omega

theorem prev_node : node (origin a) (prev a)= -1 := by
  rw [node,gap,prev_val,origin_val,Nat.cast_sub Nat.one_le_two_pow,Nat.cast_one];ring

theorem plus_matrix (φ:TruncatedProbeMenu.Base→+*R) (ha:0<a) (hp:(2:R)^(a+1)=0)
    (G:Layout a B) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)) :
    weights G (origin a+1) (0:R) p i j=
      if (G.colSlot p j).val=(G.rowSlot p i).val+1 then 1 else 0 := by
  let t:=origin a+1
  have eq : t=address G i j ↔ (G.colSlot p j).val=(G.rowSlot p i).val+1 := by
    have e:=address_gap G i j
    have n:node (origin a) t=1:=plus_node ha
    constructor
    · intro h;rw [←h,n] at e;omega
    · intro h;apply ZMod.val_injective
      unfold node gap at e n;omega
  change probe R (origin a) t _ 0=_
  by_cases h:t=address G i j
  · rw [if_pos (eq.mp h),←h];exact plus_one φ ha hp
  · rw [if_neg (fun q=>h (eq.mpr q))];exact offDiagonal _ _ _ h

theorem crossing_zero {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (lab:Printed L s)
    (small:d<a) (t:Word (a+1)) (atLevel:Active d t) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (v:Target s p g d n) :
    targetCoeff L s small t (0:R) p g i v=0 := by
  have cross:=address_cross L s lab small t atLevel p g i v.1.val v.1.property.1
  have ne:t≠FiniteTiles.anchor L small p g i v.1.val:=by
    intro h;apply cross;rw [h,gap,sub_self];exact dvd_zero _
  rw [targetCoeff,coefAt,mode,offDiagonal _ _ _ ne,zero_mul]

#print axioms plus_matrix
#print axioms prev_diagonal
#print axioms crossing_zero

end Paper7.MeshRatio
