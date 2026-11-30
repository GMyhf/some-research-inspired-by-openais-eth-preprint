import Paper7.AlgebraPermissionTransferGramOriginal
import Paper7.AlgebraPermissionTransferCombined

/-! A polynomial working precision from the original occurrence count
covers the exact determinant and its product with the model count.
Every integer denominator and final dividend fits the signed division. -/
namespace Paper7.PermissionTransferReadBudget
open PermissionTransferRank PermissionTransferIndices PermissionTransferCramer PermissionTransferTables
  PermissionTransferCoefficientHeight PermissionTransferGramOriginal PermissionGaussianCapacity

def bits (h:ℕ):=budget h+h+2

theorem columns (h:ℕ):0<ncol h:=by rw [PermissionTransferSolver.ncols];exact Nat.choose_pos (by omega)

theorem determinant_bits (h:ℕ):detBits h+h<precision (ncol h) (bits h):=by
  let c:=ncol h;let g:=budget h
  have siz:Fintype.card (Col h)=c:=(Fintype.card_congr (order h)).symm.trans (Fintype.card_fin _)
  have cg:Nat.clog 2 c≤c:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le
  have gp:gramBits h≤g:=room h
  have p:0<c:=columns h
  have cpart:c*(gramBits h+Nat.clog 2 c)≤c*(g+c):=Nat.mul_le_mul_left c (Nat.add_le_add gp cg)
  have fh:h≤c*h:=Nat.le_mul_of_pos_left _ p
  rw [detBits,siz]
  change c*(gramBits h+Nat.clog 2 c)+h<2*(c*(g+h+2+c))+2
  nlinarith only [cpart,fh,Nat.zero_le (c*(g+h+2+c)),Nat.zero_le c]

theorem den_fit (h:ℕ):(PermissionTransferCramer.den h).natAbs<2^precision (ncol h) (bits h):=
  PermissionGaussianPhysicalCells.limit (PermissionTransferCoefficientHeight.denominator h)
    ((Nat.le_add_right _ h).trans_lt (determinant_bits h))

theorem product_fit (h count:ℕ) (upper:count≤2^h):
    (PermissionTransferCramer.den h*(count:ℤ)).natAbs<2^precision (ncol h) (bits h):=by
  have large:|(count:ℤ)|≤(2:ℤ)^h:=by rw [abs_of_nonneg (by positivity)];exact_mod_cast upper
  apply PermissionGaussianPhysicalCells.limit _ (determinant_bits h)
  rw [abs_mul,pow_add]
  exact mul_le_mul (PermissionTransferCoefficientHeight.denominator h) large (abs_nonneg _) (by positivity)

theorem height (h:ℕ) (j:Fin (ncol h+1)):PermissionGaussianMinors.Height (system h j) (bits h):=by
  have room:budget h≤bits h:=by unfold bits;omega
  exact fun i k=>(PermissionTransferGramOriginal.height h j i k).trans (pow_le_pow_right₀ (by norm_num) room)

#print axioms determinant_bits
#print axioms product_fit
end Paper7.PermissionTransferReadBudget
