import Paper7.MainLayoutBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Integer measurement rows are precisely the concrete character rows whose
number of antisymmetric sites falls outside the interpolation interval. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial
variable {T A : Type} [Fintype T] [DecidableEq T] [LinearOrder A] [Fintype A]

def negativeSites (k:Label T A) := Finset.univ.filter (fun i => (k i).2<(k i).1)

omit [Fintype A] in
theorem character_exchange (k u:Label T A) (i:T) :
    (character k (exchange i u):ℚ)=sign (k i)*character k u := by
  have terms (t:T) : atom (k t) (exchange i u t) =
      (if t=i then (sign (k i):ℚ) else 1)*atom (k t) (u t) := by
    by_cases h:t=i
    · subst t; simp [exchange,atom_exchange]
    · simp [exchange,h]
  simp only [character,terms,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]

omit [Fintype A] [DecidableEq T] in
theorem character_full (k u:Label T A) :
    (character k (full u):ℚ)=(-1:ℚ)^(negativeSites k).card*character k u := by
  simp only [character,full,atom_exchange,Finset.prod_mul_distrib]
  congr 1
  simp [sign,Finset.prod_ite,negativeSites]

omit [Fintype A] in
theorem weight_character (k:Label T A) :
    weightOp (character k) = ((negativeSites k).card:ℚ) • character k := by
  funext u
  rw [weight_apply]
  have term (t:T) : character k u-character k (exchange t u) =
      if (k t).2<(k t).1 then (2:ℚ)*character k u else 0 := by
    rw [character_exchange]
    by_cases h:(k t).2<(k t).1 <;> simp [sign,h]; ring
  simp only [term,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,negativeSites,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype A] in
theorem walk_character (j : ℕ) (k:Label T A) :
    walk j (character k) = ((negativeSites k).card:ℚ)^j • character k := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    change weightOp (walk j (character k))=_
    rw [ih,map_smul,weight_character,smul_smul,pow_succ]

omit [Fintype A] in
theorem operator_character (p:ℚ[X]) (k:Label T A) :
    operator p (character k) =
      ((-1:ℚ)^(negativeSites k).card*p.eval ((negativeSites k).card:ℚ)) • character k := by
  funext u
  rw [operator_apply,eval_eq_sum,Polynomial.sum]
  simp only [walk_character,Pi.smul_apply,smul_eq_mul,character_full,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def bad (lo k : ℕ) (b : Label T A) : Prop :=
  ¬(lo≤(negativeSites b).card ∧ (negativeSites b).card≤lo+k)

instance (lo k : ℕ) (b:Label T A) : Decidable (bad lo k b) := by unfold bad; infer_instance

def measurementRows (lo k:ℕ) : Finset (Label T A) := Finset.univ.filter (bad lo k)

omit [Fintype A] [DecidableEq T] in
theorem integral_character (k u:Label T A) : ((character k u:ℤ):ℚ)=(character k u:ℚ) := by
  simp only [character,Int.cast_prod]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h:u t=k t
  · simp [atom,h]
  · by_cases e:u t=(k t).swap <;> by_cases n:(k t).2<(k t).1 <;> simp [atom,sign,h,e,n]

omit [Fintype A] [DecidableEq T] in
theorem entry_abs (k u:Label T A) : |(character k u:ℤ)|≤1 := by
  rw [character,Finset.abs_prod]
  calc
    _ ≤ ∏ _t:T, (1:ℤ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun t _ => by
      unfold atom sign
      split_ifs <;> norm_num)
    _ = _ := by simp

omit [Fintype A] in
theorem good_fixed (lo k:ℕ) (b:Label T A) (good : ¬bad lo k b) :
    operator (alternator lo k) (character b)=character b := by
  obtain ⟨lower,upper⟩ := Classical.not_not.mp good
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le lower
  have hj : j≤k := by omega
  rw [operator_character,eq,alternator_at lo k j hj,←mul_pow]
  norm_num

theorem measurement_kernel (lo k:ℕ) (x:Label T A→ℚ)
    (measured : ∀b∈measurementRows (A := A) (T := T) lo k, ∑ v,(character b v:ℤ)*x v=0) :
    operator (alternator lo k) x=x := by
  classical
  let coefficient (b:Label T A) := ∑ v,dual b v*x v
  have hc (b:Label T A) (hb:bad lo k b) : coefficient b=0 := by
    have eq := measured b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
    simp only [integral_character] at eq
    calc
      _ = (∑ v,character b v*x v)/(∏ t,normSq (b t)) := by
        unfold coefficient
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v _
        rw [dual_eq,div_mul_eq_mul_div]
      _ = 0 := by rw [eq,zero_div]
  have expansion : x = ∑b, coefficient b • character b := basis_expansion x
  conv_lhs => rw [expansion,map_sum]
  conv_rhs => rw [expansion]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul]
  by_cases hb:bad lo k b
  · rw [hc b hb,zero_smul,zero_smul]
  · rw [good_fixed lo k b hb]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.good_fixed
#print axioms Paper7.MainLayout.measurement_kernel
#print axioms Paper7.MainLayout.entry_abs
