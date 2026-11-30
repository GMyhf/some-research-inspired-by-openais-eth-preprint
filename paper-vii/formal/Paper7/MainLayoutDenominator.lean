import Paper7.MainLayoutIntegers
import Paper7.MainLayoutGeometry
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Explicit integer coefficients of k! Q! times every physical row, for the
actual nodes 1,...,Q. Bump denominators divide the factorial even when the
mismatch set is empty. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

variable {Q:ℕ} {A V I F K:Type} [LinearOrder A] [Fintype A]

def node (s:Fin Q) : ℚ := s.val+1

def siteDen (S:Finset (Fin Q)) : ℕ := ∏t∈S,(t.val+1)

theorem siteDen_dvd (S:Finset (Fin Q)) : siteDen S∣Q.factorial := by
  have all : ∏t:Fin Q,(t.val+1)=Q.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun k => k+1) Q,Finset.prod_range_add_one_eq_factorial]
  rw [←all]
  exact Finset.prod_dvd_prod_of_subset S Finset.univ (fun i => i.val+1) (Finset.subset_univ S)

noncomputable def intBump (S:Finset (Fin Q)) : ℤ[X] := ∏t∈S,(C ((t.val+1:ℕ):ℤ)-X)

omit [Fintype A] in
theorem mapped_bump (u y:Label (Fin Q) A) :
    (intBump (mismatch u y)).map (Int.castRingHom ℚ)=
    C (siteDen (mismatch u y):ℚ)*bump node u y := by
  classical
  simp only [intBump,Polynomial.map_prod,Polynomial.map_sub,map_C,Polynomial.map_X,Int.coe_castRingHom,
    Int.cast_natCast,siteDen,Nat.cast_prod,map_prod,bump,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  have nz : (node t:ℚ)≠0 := by dsimp [node]; positivity
  change C ((t.val+1:ℕ):ℚ)-X = C ((t.val+1:ℕ):ℚ)*(1-C (node t)⁻¹*X)
  have same : ((t.val+1:ℕ):ℚ)=node t := by simp [node]
  rw [same,mul_sub,mul_one,←mul_assoc,←C_mul,mul_inv_cancel₀ nz,map_one,one_mul]

noncomputable def intRow (lo k:ℕ) (u y:Label (Fin Q) A) : ℤ[X] :=
  let z := intMatrix lo k u y
  let S := mismatch u y
  C ((Q.factorial:ℤ)*((if u=y then (k.factorial:ℤ) else 0)-z))+
    C (((Q.factorial/siteDen S:ℕ):ℤ)*z)*intBump S

theorem cleared_row (lo k:ℕ) (u y:Label (Fin Q) A) :
    (intRow lo k u y).map (Int.castRingHom ℚ)=
      C ((k.factorial*Q.factorial:ℕ):ℚ)*row (alternator lo k) node u y := by
  have ratio : ((Q.factorial/siteDen (mismatch u y):ℕ):ℚ)*(siteDen (mismatch u y):ℚ)=Q.factorial := by
    exact_mod_cast Nat.div_mul_cancel (siteDen_dvd (mismatch u y))
  simp only [intRow,Polynomial.map_add,Polynomial.map_mul,map_C,Int.coe_castRingHom,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ite,Int.cast_zero,cleared_matrix,mapped_bump,
    row,Nat.cast_mul]
  simp only [map_mul,map_sub,map_natCast]
  have rel := congrArg (C : ℚ→ℚ[X]) ratio
  simp only [map_mul,map_natCast] at rel
  by_cases equal:u=y
  · simp only [if_pos equal,map_natCast,map_one]
    rw [←rel]
    ring
  · simp only [if_neg equal,map_zero]
    rw [←rel]
    ring

variable [Fintype V] [DecidableEq V] {target:I→V} {owner:I→F}
variable (P:Packing (Fin Q) A V I F K target owner)

noncomputable def intPhysical (lo k:ℕ) (i:I) (v:V) : ℤ[X] :=
  pushRow (P.cells (P.place i).1) (intRow lo k (P.place i).2) v

omit [Fintype V] in
theorem cleared_physical (lo k:ℕ) (i:I) (v:V) :
    (intPhysical P lo k i v).map (Int.castRingHom ℚ)=
      C ((k.factorial*Q.factorial:ℕ):ℚ)*P.physicalRow (alternator lo k) node i v := by
  unfold intPhysical Packing.physicalRow pushRow
  rw [Polynomial.map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  · exact cleared_row lo k (P.place i).2 y
  · simp

end Paper7.MainLayout

#print axioms Paper7.MainLayout.cleared_row
#print axioms Paper7.MainLayout.cleared_physical
