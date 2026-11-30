import Paper7.GlobalSlotSparse

/-! Concrete witnesses for both independent losses in the corner theorem.
The second polynomial has a double occurrence in the least-scale slot
and vanishes on every corner, while retaining a nonzero slot coefficient. -/
noncomputable section
namespace Paper7.GlobalSlot
open MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J F:Type} [Fintype J] [Field F]

def bumped (j:J):J→₀ℕ:=ones J+Finsupp.single j 1
theorem bumped_ne (j:J):bumped j≠ones J:=by
  intro eq_;have e:=DFunLike.congr_fun eq_ j;simp [bumped] at e

theorem mono_point (h:J→ℕ) (u:J→Bool) (m:J→₀ℕ) (c:F) (occ:occupied m):
    eval (point h u) (monomial m c)=if ∀j,u j=true then c*(2:F)^weighted h m else 0:=by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by intro j;exact pow_zero _)]
  by_cases all_:∀j,u j=true
  · rw [if_pos all_];simp only [point,all_,if_true,←pow_mul,weighted,prod_pow_eq_pow_sum]
  · rw [if_neg all_];obtain ⟨j,hj⟩:=not_forall.mp all_
    rw [prod_eq_zero (mem_univ j) (by rw [point,if_neg hj,zero_pow (occ j).ne']),mul_zero]

theorem bumped_weight (h:J→ℕ) (j:J):weighted h (bumped j)=volume h+h j:=by
  simp only [weighted,bumped,Finsupp.coe_add,Pi.add_apply,ones_val,mul_add,mul_one,sum_add_distrib,volume]
  congr 1;rw [sum_eq_single j]
  · simp
  · intro k _ ne_;simp [Finsupp.single_eq_of_ne ne_]
  · simp

def precisionWitness (h:J→ℕ) (p:ℤ):MvPolynomial J F:=monomial (ones J) ((2:F)^(p-volume h))
def repeatedWitness (h:J→ℕ) (j:J) (lam:ℤ):MvPolynomial J F:=
    monomial (bumped j) ((2:F)^(-lam))-monomial (ones J) ((2:F)^(-lam)*(2:F)^h j)

theorem precision_witness (v:Val (K:=F)) (normal:v 2=1) (h:J→ℕ) (p:ℤ):
    (∀u,At v p (eval (point h u) (precisionWitness h p))) ∧
    v (coeff (ones J) (precisionWitness h p))=((p-volume h:ℤ):WithTop ℤ):=by
  have occ:occupied (ones J):=fun _=>Nat.zero_lt_one
  constructor
  · intro u;rw [precisionWitness,mono_point _ _ _ _ occ,volume_ones];split_ifs
    · unfold At;rw [v.map_mul,zpow_value v normal,pow_value v normal,←WithTop.coe_add,sub_add_cancel]
    · exact at_zero v _
  · rw [precisionWitness,coeff_monomial,if_pos rfl,zpow_value v normal]

theorem repeated_witness (v:Val (K:=F)) (normal:v 2=1) (h:J→ℕ) (j:J) (lam:ℤ):
    (∀u,eval (point h u) (repeatedWitness (F:=F) h j lam)=0) ∧
    (∀m,At v 0 (coeff m (C ((2:F)^lam)*repeatedWitness h j lam))) ∧
    v (coeff (ones J) (repeatedWitness h j lam))=(((h j:ℤ)-lam):WithTop ℤ):=by
  have occ:occupied (ones J):=fun _=>Nat.zero_lt_one
  have twice:occupied (bumped j):=by intro i;change 0<1+Finsupp.single j 1 i;omega
  have cn:(2:F)^lam*(2:F)^(-lam)=1:=by rw [←zpow_add₀ (two_ne v normal)];simp
  refine ⟨?_,?_,?_⟩
  · intro u;rw [repeatedWitness,map_sub,mono_point _ _ _ _ twice,mono_point _ _ _ _ occ,bumped_weight,volume_ones]
    split_ifs <;>simp [pow_add];ring
  · intro m;simp only [repeatedWitness,coeff_C_mul,coeff_sub,coeff_monomial,mul_sub]
    split_ifs <;>simp only [mul_zero,sub_zero,zero_sub,←mul_assoc,cn,one_mul]
    all_goals first | (rename_i h1 h2;exact False.elim (bumped_ne j (h1.trans h2.symm))) | exact at_zero v _ | exact at_neg v (at_mono v (by exact_mod_cast Nat.zero_le (h j)) (pow_value v normal (h j)).ge) | simp [At]
  · rw [repeatedWitness,coeff_sub,coeff_monomial,if_neg (bumped_ne j),coeff_monomial,if_pos rfl,zero_sub,v.map_neg,v.map_mul,zpow_value v normal,pow_value v normal,←WithTop.coe_add];congr 1;ring

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.precision_witness
#print axioms Paper7.GlobalSlot.repeated_witness
