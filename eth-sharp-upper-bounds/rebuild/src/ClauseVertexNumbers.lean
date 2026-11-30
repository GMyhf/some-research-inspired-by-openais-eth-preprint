import ClauseSelectedColumns

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh ETHSharpOuter.BinaryCode
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

def cubeNumber {r : Nat} (u : Cube r) : Nat :=
  (wordRank r (fun j=>bitF2.symm (u j))).val

theorem cubeNumber_lt {r : Nat} (u : Cube r) :
    cubeNumber u < 2^r := (wordRank r _).isLt

theorem cubeNumber_bit {r : Nat} (u : Cube r) (j : Fin r) :
    (cubeNumber u).testBit j.val = bitF2.symm (u j) := by
  have h := congrFun ((wordRank r).symm_apply_apply (fun i=>bitF2.symm (u i))) j
  change decide (cubeNumber u / 2^j.val % 2 = 1) = bitF2.symm (u j) at h
  simpa only [Nat.testBit_eq_decide_div_mod_eq] using h

theorem cubeNumber_xor {r : Nat} (u v : Cube r) :
    cubeNumber (u+v) = (cubeNumber u ^^^ cubeNumber v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i<r
  · let j : Fin r := ⟨i,hi⟩
    change (cubeNumber (u+v)).testBit j.val =
      Bool.xor ((cubeNumber u).testBit j.val) ((cubeNumber v).testBit j.val)
    rw [cubeNumber_bit,cubeNumber_bit,cubeNumber_bit]
    change bitF2.symm (u j+v j) = Bool.xor (bitF2.symm (u j)) (bitF2.symm (v j))
    have h (a b : Bool) : bitF2.symm (bitF2 a+bitF2 b)=Bool.xor a b := by
      cases a <;> cases b <;> decide
    simpa only [Equiv.apply_symm_apply] using h (bitF2.symm (u j)) (bitF2.symm (v j))
  · have h (x : Cube r) : (cubeNumber x).testBit i = false :=
      Nat.testBit_lt_two_pow ((cubeNumber_lt x).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    simp only [h]
    rfl

theorem edge_vertex_number (r D : Nat) (i : Fin (2^r*D)) :
    cubeNumber (edgeEquiv r D i).1 = i.val / D := by
  let j := (finProdFinEquiv.symm i).1
  have h : (edgeEquiv r D i).1 =
      (fun a=>bitF2 ((wordRank r).symm j a)) := rfl
  unfold cubeNumber
  rw [h]
  have e : (fun a=>bitF2.symm (bitF2 ((wordRank r).symm j a))) =
      (wordRank r).symm j := by funext a; exact Equiv.symm_apply_apply _ _
  rw [e,Equiv.apply_symm_apply]
  rfl

#print axioms cubeNumber_bit
#print axioms cubeNumber_xor
#print axioms edge_vertex_number
end SharpETH.GeneralSender.ClauseBank



