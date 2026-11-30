import ClauseTannerPackedRow
import ClauseTannerBasisAxis

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

theorem mask_xor_exact (w a b : Nat) :
    List.zipWith Bool.xor (mask w a) (mask w b)=mask w (a ^^^ b) := by
  apply List.ext_getElem
  · simp [List.length_zipWith,size]
  · intro i hl hr
    rw [List.getElem_zipWith]
    simp only [mask,low_digits,List.getElem_ofFn,Nat.testBit_xor]

theorem mask_bounded_injective (w a b : Nat)
    (ha : a<2^w) (hb : b<2^w) :
    mask w a=mask w b ↔ a=b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases I : i<w
    · have r := List.getElem_ofFn (f:=fun j : Fin w=>a.testBit j.val)
        (i:=i) (by simpa only [List.length_ofFn] using I)
      have q := List.getElem_ofFn (f:=fun j : Fin w=>b.testBit j.val)
        (i:=i) (by simpa only [List.length_ofFn] using I)
      simp only [mask,low_digits] at h
      simpa only [h,q] using r.symm
    · have pw : 2^w≤2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt I)
      rw [Nat.testBit_lt_two_pow (ha.trans_le pw),Nat.testBit_lt_two_pow (hb.trans_le pw)]
  · rintro rfl
    rfl

theorem packed_shift_numeric (d r rank : Nat) (fit : rank<2^(d*r)) (port : Fin d) :
    packedRow d r rank port.val = mask r (cubeNumber (shiftAt r d rank port)) := by
  rw [packed_row_exact d r rank fit port,mask,low_digits]
  apply congrArg List.ofFn
  funext j
  rw [matrixAt_rank_bit d r rank fit port j,shiftAt_rank_bit r d rank fit port j]

theorem packed_local_coefficient (t d rank : Nat) (fit : rank<2^(t*d))
    (row : Fin t) (port : Fin d) :
    (((mask (t*d) rank).drop (row.val*d+port.val)).take 1).headD false =
      matrixAt t d rank row port := by
  have r : row.val*d+d≤t*d := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right d (Nat.succ_le_of_lt row.isLt)
  have j : row.val*d+port.val<(mask (t*d) rank).length := by
    rw [size]
    have h := port.isLt
    omega
  rw [matrixAt_rank_bit t d rank fit row port]
  have e := List.drop_eq_getElem_cons (l:=mask (t*d) rank) j
  rw [e]
  simp only [List.take_succ_cons,List.take_zero,List.headD_cons,mask,low_digits,List.getElem_ofFn]
  rw [Nat.add_comm,Nat.mul_comm row.val d]

#print axioms mask_xor_exact
#print axioms mask_bounded_injective
#print axioms packed_shift_numeric
#print axioms packed_local_coefficient
end SharpETH.GeneralSender.ClauseBank


