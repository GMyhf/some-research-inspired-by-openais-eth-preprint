import ClauseTannerRankBits
import Paper7.NativeDfsLeafMaskFile

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryLocal

def packedRow (c d rank j : Nat) :=
  ((mask (c*d) rank).drop (d*j)).take d

theorem packed_row_exact (c d rank : Nat) (fit : rank<2^(c*d)) (i : Fin c) :
    packedRow c d rank i.val = List.ofFn (matrixAt c d rank i) := by
  have bound : d*i.val+d≤c*d := by
    simpa only [Nat.mul_succ,Nat.mul_comm c d] using
      Nat.mul_le_mul_left d (Nat.succ_le_of_lt i.isLt)
  have len : d≤(mask (c*d) rank).length-d*i.val := by
    rw [size]
    omega
  unfold packedRow
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn,min_eq_left len]
  · intro p h₁ h₂
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,mask,low_digits]
    rw [matrixAt_rank_bit c d rank fit i]
    change rank.testBit (d*i.val+p) = rank.testBit (p+d*i.val)
    rw [Nat.add_comm]

#print axioms packed_row_exact
end SharpETH.GeneralSender.ClauseBank

