import ClauseTannerBasisAxis

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode ETHSharpOuter.ETHSharpWalsh.Cayley

def withinSide (q half : Nat) := if q<half then q else q-half

theorem basis_axis_left_index (m B : Nat)
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) :
    (basisAxis m B (.inl (v,r))).val=(oneSideAxis m B (v,r)).val := rfl

theorem basis_axis_right_index (m B : Nat)
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) :
    (basisAxis m B (.inr (v,r))).val=basisOneSide m B+(oneSideAxis m B (v,r)).val := rfl

private theorem axis_coordinates (m B : Nat) (v : Cube (dimension m B))
    (r : Fin (localRows m B)) :
    ((oneSideAxis m B (v,r)).val/localRows m B,(oneSideAxis m B (v,r)).val%localRows m B) =
      (cubeNumber v,r.val) := by
  have pos : 0<localRows m B := r.isLt.pos
  rw [oneSide_repr,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt r.isLt,Nat.mod_eq_of_lt r.isLt,Nat.zero_add]

theorem decode_right_axis (m B : Nat) (v : Cube (dimension m B))
    (r : Fin (localRows m B)) :
    let i := (basisAxis m B (.inr (v,r))).val
    let x := withinSide i (basisOneSide m B)
    (x/localRows m B,x%localRows m B)=(cubeNumber v,r.val) := by
  have q := (oneSideAxis m B (v,r)).isLt
  simpa only [withinSide,basis_axis_right_index,if_neg (show
      ¬basisOneSide m B+(oneSideAxis m B (v,r)).val<basisOneSide m B by omega),
    Nat.add_sub_cancel_left] using axis_coordinates m B v r

theorem decode_left_axis (m B : Nat) (v : Cube (dimension m B))
    (r : Fin (localRows m B)) :
    let i := (basisAxis m B (.inl (v,r))).val
    let x := withinSide i (basisOneSide m B)
    (x/localRows m B,x%localRows m B)=(cubeNumber v,r.val) := by
  simpa only [withinSide,basis_axis_left_index,if_pos (oneSideAxis m B (v,r)).isLt] using
    axis_coordinates m B v r

#print axioms decode_left_axis
#print axioms decode_right_axis
end SharpETH.GeneralSender.ClauseBank
