import Paper7.NativeMersenneRestricted
import Paper7.FinitePrecisionModeChoices

/-! A legal selected source address takes one mode in each first pinned
row, only constants in all other rows, and excludes all unused modes. -/
noncomputable section
namespace Paper7.NativeMersenne
open Fintype Finset MvPolynomial NativePacketSum
open scoped BigOperators

theorem first_rows {Z R:Type} [Fintype Z] [DecidableEq Z] [CommRing R]
    (hk:k≤n) (A:Fin n→Z→R) (col:Fin k→Z):
    coeff (histogram col) (∏i:Fin n,literal (decide (i.val<k)) (affine 0 (A i)))=
      rowSum col (fun i=>A (i.castLE hk)):=by
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [Fin.prod_univ_add]
  have pos (i:Fin k):decide ((Fin.castAdd h i).val<k)=true:=decide_eq_true i.isLt
  have neg (i:Fin h):decide ((Fin.natAdd k i).val<k)=false:=decide_eq_false (by simp)
  simp only [pos,neg,literal,if_true,Bool.false_eq_true,if_false,affine,map_zero,zero_add]
  let rest:MvPolynomial Z R:=∏i:Fin h,((1:MvPolynomial Z R)-∑b:Z,C (A (Fin.natAdd k i) b)*X b)
  change coeff (histogram col) (linearRows (fun i:Fin k=>A (Fin.castAdd h i))*rest)=_
  rw [pinned_rows];have one:constantCoeff rest=1:=by simp [rest]
  rw [one,mul_one];rfl

theorem selected_original_rows {Z Y R:Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [CommRing R]
    (hk:k≤n) (A:Fin n→Y→R) (e:Z↪Y) (col:Fin k→Z):
    coeff (histogram (e∘col)) (∏i:Fin n,literal (decide (i.val<k)) (affine 0 (A i)))=
      rowSum col (fun i z=>A (i.castLE hk) (e z)):=by rw [first_rows hk,selected_rows]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.selected_original_rows
