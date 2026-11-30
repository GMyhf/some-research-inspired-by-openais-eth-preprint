import ClauseVertexNumbers

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

theorem wordAt_rank_bit (w rank : Nat) (fit : rank<2^w) (i : Fin w) :
    wordAt w rank i = rank.testBit i.val := by
  change decide (((rank % 2^w) / 2^i.val) % 2 = 1) = _
  rw [Nat.mod_eq_of_lt fit, Nat.testBit_eq_decide_div_mod_eq]

theorem matrixAt_rank_bit (c d rank : Nat) (fit : rank<2^(c*d)) (i : Fin c) (j : Fin d) :
    matrixAt c d rank i j = rank.testBit (j.val+d*i.val) := by
  change wordAt (c*d) rank (finProdFinEquiv (i,j)) = _
  exact wordAt_rank_bit (c*d) rank fit (finProdFinEquiv (i,j))

theorem shiftAt_rank_bit (r D rank : Nat) (fit : rank<2^(D*r)) (i : Fin D) (j : Fin r) :
    (cubeNumber (shiftAt r D rank i)).testBit j.val = rank.testBit (j.val+r*i.val) := by
  rw [cubeNumber_bit,shiftAt,Equiv.symm_apply_apply,matrixAt_rank_bit D r rank fit]

#print axioms wordAt_rank_bit
#print axioms matrixAt_rank_bit
#print axioms shiftAt_rank_bit
end SharpETH.GeneralSender.ClauseBank
