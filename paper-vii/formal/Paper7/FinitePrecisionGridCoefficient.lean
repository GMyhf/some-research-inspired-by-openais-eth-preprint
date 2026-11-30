import Paper7.FinitePrecisionGridHeights
import Paper7.FinitePrecisionAddressWriter
import Mathlib.Algebra.BigOperators.Intervals

/-! Generate the shared integer-grid coefficient in binary without a
table of grid points. The public half of K is a shifted read. -/

namespace Paper7.IntegerGrid

open BitStream BinaryPanel WordSimulation Finset
open scoped BigOperators
variable {I:Type}

theorem closed_form (k:ℕ) :
    coefficient k=-(if k%2=0 then ((k/2:ℕ):ℤ)*((k-1:ℕ):ℤ) else (k:ℤ)*((k/2:ℕ):ℤ)) := by
  let t:=∑j:Fin k,j.val
  have twice : t*2=k*(k-1) := by
    rw [←sum_range_id_mul_two,←Fin.sum_univ_eq_sum_range (fun j=>j)]
  have heq : coefficient k=-(t:ℤ):=by simp [coefficient,node,t]
  rw [heq]
  congr 1
  by_cases par:k%2=0
  · rw [if_pos par]
    have hv:k=2*(k/2):=by omega
    have hm:=congrArg (fun n:ℕ=>n*(k-1)) hv
    dsimp only at hm
    have eq:t=(k/2)*(k-1):=by nlinarith
    exact_mod_cast eq
  · rw [if_neg par]
    have hv:k-1=2*(k/2):=by omega
    have hm:=congrArg (fun n:ℕ=>k*n) hv
    dsimp only at hm
    have eq:t=k*(k/2):=by nlinarith
    exact_mod_cast eq

def coefficientCode (k B:ℕ) : Code I B :=
  let original:=literal (I:=I) B (k:ℤ)
  let half:=literal (I:=I) B ((k/2:ℕ):ℤ)
  let pair:=if k%2=0 then bind .mul half (bind .sub original (literal B 1)) else bind .mul original half
  bind .sub (literal B 0) pair

theorem coefficient_run (k B:ℕ) (hk:2≤k) (x:I→Bool) :
    (coefficientCode k B).run x=enc B (coefficient k) := by
  rw [closed_form]
  by_cases h:k%2=0
  · simp only [coefficientCode,if_pos h]
    have sub:=bind_run (B:=B) .sub (literal (I:=I) B (k:ℤ)) (literal B 1) x
      (literal_run _ _) (literal_run _ _)
    have mul:=bind_run (B:=B) .mul (literal B ((k/2:ℕ):ℤ)) _ x (literal_run _ _) sub
    have neg:=bind_run (B:=B) .sub (literal B 0) _ x (literal_run _ _) mul
    rw [neg]
    simp only [arithmetic,zero_sub,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  · simp only [coefficientCode,if_neg h]
    have mul:=bind_run (B:=B) .mul (literal (I:=I) B (k:ℤ)) (literal B ((k/2:ℕ):ℤ)) x
      (literal_run _ _) (literal_run _ _)
    have neg:=bind_run (B:=B) .sub (literal B 0) _ x (literal_run _ _) mul
    rw [neg];simp [arithmetic]

theorem coefficient_cost (k B:ℕ) : (coefficientCode (I:=I) k B).gates≤4*B+3*gateBudget B := by
  dsimp only [coefficientCode]
  by_cases h:k%2=0
  · rw [if_pos h]
    have hs:=bind_cost (I:=I) .sub (literal B (k:ℤ)) (literal B 1)
    have hm:=bind_cost (I:=I) .mul (literal B ((k/2:ℕ):ℤ)) (bind .sub (literal B (k:ℤ)) (literal B 1))
    have hn:=bind_cost (I:=I) .sub (literal B 0) (bind .mul (literal B ((k/2:ℕ):ℤ)) (bind .sub (literal B (k:ℤ)) (literal B 1)))
    simp only [literal_cost] at hs hm hn
    omega
  · rw [if_neg h]
    have hm:=bind_cost (I:=I) .mul (literal B (k:ℤ)) (literal B ((k/2:ℕ):ℤ))
    have hn:=bind_cost (I:=I) .sub (literal B 0) (bind .mul (literal B (k:ℤ)) (literal B ((k/2:ℕ):ℤ)))
    simp only [literal_cost] at hm hn
    omega

theorem read_half (k B:ℕ) : copyLow B (tailBits (low (B+1) k [])) []=low B (k/2) [] := copy_low B (k/2) []

#print axioms closed_form
#print axioms coefficient_run
#print axioms coefficient_cost

end Paper7.IntegerGrid
