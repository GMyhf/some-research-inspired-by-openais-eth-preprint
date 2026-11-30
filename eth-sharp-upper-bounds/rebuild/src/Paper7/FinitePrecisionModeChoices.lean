import Paper7.FinitePrecisionNativeModes
import Paper7.AlgebraPacketContraction

/-! Enumerate actual affine row choices to evaluate one specified child
coefficient. Its dyadic weight is deduced term by term. -/

namespace Paper7.ModeChoices

open MvPolynomial Finset NativePacketSum
open scoped BigOperators

variable {I Z R:Type} [Fintype I] [Fintype Z] [DecidableEq Z] [CommRing R]

noncomputable def exponent : Option Z→(Z→₀ℕ)
  | none=>0
  | some z=>Finsupp.single z 1

noncomputable def degreeOf (pick:I→Option Z) := ∑i,exponent (pick i)

def weight (w:Z→ℕ) (e:Z→₀ℕ) := ∑z,e z*w z

def action (v:R) (c:Z→R) : Option Z→R
  | none=>v
  | some z=>c z

noncomputable def coefficient (β:Z→₀ℕ) (v:I→R) (c:I→Z→R) : R := by
  classical exact ∑pick:I→Option Z,if degreeOf pick=β then ∏i,action (v i) (c i) (pick i) else 0

omit [DecidableEq Z] in
theorem affine_actions (v:R) (c:Z→R) :
    affine v c=∑s:Option Z,monomial (exponent s) (action v c s) := by
  rw [Fintype.sum_option]
  simp only [affine,exponent,action,C_mul_X_eq_monomial]
  rfl

omit [Fintype Z] [DecidableEq Z] in
private theorem monomial_prod (pick:I→Option Z) (v:I→R) (c:I→Z→R) :
    (∏i,monomial (exponent (pick i)) (action (v i) (c i) (pick i)))=
      monomial (degreeOf pick) (∏i,action (v i) (c i) (pick i)) := by
  classical
  have he (s:Finset I) : (∏i∈s,monomial (exponent (pick i)) (action (v i) (c i) (pick i))) =
      monomial (∑i∈s,exponent (pick i)) (∏i∈s,action (v i) (c i) (pick i)) := by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>rw [prod_insert hi,prod_insert hi,sum_insert hi,ih,monomial_mul]
  exact he univ

theorem coeff_affine (β:Z→₀ℕ) (v:I→R) (c:I→Z→R) :
    coeff β (∏i,affine (v i) (c i))=coefficient β v c := by
  classical
  simp_rw [affine_actions]
  rw [Fintype.prod_sum,coeff_sum,coefficient]
  apply sum_congr rfl
  intro pick _
  rw [monomial_prod,coeff_monomial]

omit [DecidableEq Z] in
theorem signed_literal (b:Bool) (v:R) (c:Z→R) :
    literal b (affine v c)=affine (if b then v else 1-v) (fun z=>if b then c z else -c z) := by
  cases b with
  | true=>rfl
  | false=>
    simp only [literal,Bool.false_eq_true,if_false,affine,map_sub,map_one,map_neg,neg_mul,sum_neg_distrib]
    ring

theorem coeff_rows (β:Z→₀ℕ) (bits:I→Bool) (v:I→R) (c:I→Z→R) :
    coeff β (∏i,literal (bits i) (affine (v i) (c i)))=
      coefficient β (fun i=>if bits i then v i else 1-v i)
        (fun i z=>if bits i then c i z else -c i z) := by
  simp_rw [signed_literal]
  exact coeff_affine _ _ _

theorem pick_weight (w:Z→ℕ) (pick:I→Option Z) :
    weight w (degreeOf pick)=∑i,(pick i).elim 0 w := by
  simp only [weight,degreeOf,Finsupp.finset_sum_apply,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases e:pick i with
  | none=>simp [exponent]
  | some z=>simp [exponent,Finsupp.single_apply,ite_mul]

theorem coefficient_weight (w:Z→ℕ) (β:Z→₀ℕ) (v:I→R) (c:I→Z→R)
    (h:∀i z,(2:R)^(w z)∣c i z) : (2:R)^(weight w β)∣coefficient β v c := by
  classical
  unfold coefficient
  apply Finset.dvd_sum
  intro pick _
  split
  next he=>
    rw [←he,pick_weight,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    cases e:pick i with
    | none=>simp
    | some z=>exact h i z
  next=>exact dvd_zero _

theorem literal_weight (w:Z→ℕ) (β:Z→₀ℕ) (bits:I→Bool) (v:I→R) (c:I→Z→R)
    (h:∀i z,(2:R)^(w z)∣c i z) :
    (2:R)^(weight w β)∣coeff β (∏i,literal (bits i) (affine (v i) (c i))) := by
  rw [coeff_rows]
  apply coefficient_weight
  intro i z
  cases bits i with
  | true=>exact h i z
  | false=>exact dvd_neg.mpr (h i z)

omit [DecidableEq Z] in
theorem enumeration_count [DecidableEq I] :
    Fintype.card (I→Option Z)=(Fintype.card Z+1)^Fintype.card I := by simp

#print axioms coeff_rows
#print axioms literal_weight
#print axioms enumeration_count

end Paper7.ModeChoices
