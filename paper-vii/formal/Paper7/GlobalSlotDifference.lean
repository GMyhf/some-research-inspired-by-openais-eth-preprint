import Paper7.GlobalTaylorDyadic
import Paper7.FinitePrecisionSlotCoefficient
import Mathlib.Data.Finsupp.Weight

/-! The signed sum over all independently selected corners, with a separate
binary scale in each slot. Its exact value on every commutative monomial
detects missing variables and counts the weighted excess of repeated ones. -/
noncomputable section
namespace Paper7.GlobalSlot
open MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J F:Type} [Fintype J] [Field F]

def ones (J:Type) [Fintype J]:J→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun _=>1)
@[simp] theorem ones_val (j:J):ones J j=1:=rfl
def wgt (u:J→Bool):F:=∏j,if u j then 1 else -1
def point (h:J→ℕ) (u:J→Bool) (j:J):F:=if u j then (2:F)^(h j) else 0
def mix (f:(J→Bool)→F):F:=∑u,wgt u*f u
def volume (h:J→ℕ):ℕ:=∑j,h j
def weighted (h:J→ℕ) (m:J→₀ℕ):ℕ:=∑j,h j*m j
def occupied (m:J→₀ℕ):Prop:=∀j,0<m j

theorem mono_mix (h:J→ℕ) (m:J→₀ℕ) (c:F):
    mix (fun u=>eval (point h u) (monomial m c))=
      if occupied m then c*(2:F)^weighted h m else 0:=by
  let factor (j:J) (b:Bool):F:=(if b then 1 else -1)*(if b then (2:F)^h j else 0)^m j
  have one (j:J):(∑b:Bool,factor j b)=(2:F)^(h j*m j)-0^(m j):=by
    simp only [Fintype.sum_bool,factor,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul,pow_mul];ring
  have row (u:J→Bool):wgt u*eval (point h u) (monomial m c)=c*∏j,factor j (u j):=by
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by intro i;exact pow_zero _)]
    simp only [factor,wgt,point,prod_mul_distrib];ring
  change (∑u,wgt u*_)=_;simp_rw [row];rw [←mul_sum,←Fintype.prod_sum];simp_rw [one]
  by_cases occ:occupied m
  · rw [if_pos occ];congr 1
    calc
      _=∏j:J,(2:F)^(h j*m j):=by apply prod_congr rfl;intro j _;rw [zero_pow (occ j).ne',sub_zero]
      _=_:=by rw [weighted,Finset.prod_pow_eq_pow_sum]
  · rw [if_neg occ];obtain ⟨j,hj⟩:=not_forall.mp occ
    have z:m j=0:=by omega
    rw [prod_eq_zero (mem_univ j) (by simp [z]),mul_zero]

theorem mix_diff (a b:(J→Bool)→F):mix (fun u=>a u-b u)=mix a-mix b:=by
  simp only [mix,mul_sub,sum_sub_distrib]

theorem mix_sum {A:Type} (s:Finset A) (f:A→(J→Bool)→F):
    mix (fun u=>∑a∈s,f a u)=∑a∈s,mix (f a):=by
  simp only [mix,mul_sum];exact sum_comm

theorem volume_ones (h:J→ℕ):weighted h (ones J)=volume h:=by simp [weighted,volume]

theorem mono_top (h:J→ℕ) (c:F):mix (fun u=>eval (point h u) (monomial (ones J) c))=c*2^volume h:=by
  rw [mono_mix,if_pos (show occupied (ones J) by intro j;exact Nat.zero_lt_one),volume_ones]

theorem mix_polynomial (h:J→ℕ) (P:MvPolynomial J F):mix (fun u=>eval (point h u) P)=
    ∑m∈P.support,if occupied m then coeff m P*(2:F)^weighted h m else 0:=by
  have ex (u:J→Bool):eval (point h u) P=∑m∈P.support,eval (point h u) (monomial m (coeff m P)):=by
    rw [←map_sum];exact congrArg (eval (point h u)) P.as_sum
  simp_rw [ex];rw [mix_sum];exact sum_congr rfl (fun m _=>mono_mix h m _)

theorem excess_split (h:J→ℕ) {m:J→₀ℕ} (occ:occupied m):
    weighted h m=volume h+∑j,h j*(m j-1):=by
  rw [weighted,volume,←sum_add_distrib];apply sum_congr rfl;intro j _
  have e:m j=1+(m j-1):=by have:=occ j;omega
  calc h j*m j=h j*(1+(m j-1)):=congrArg (h j*·) e
       _=_:=by ring

theorem repeat_lower (h:J→ℕ) (floor:ℕ) (small:∀j,floor≤h j) {m:J→₀ℕ} (occ:occupied m) (rep:m≠ones J):
    volume h+floor≤weighted h m:=by
  have exists_:∃j,2≤m j:=by
    by_contra! e;apply rep;ext j;have:=occ j;have:=e j;simp only [ones_val];omega
  obtain ⟨j,hj⟩:=exists_;rw [excess_split h occ]
  exact Nat.add_le_add_left ((small j).trans ((Nat.le_mul_of_pos_right (h j) (by omega : 0<m j-1)).trans
    (single_le_sum (f:=fun i=>h i*(m i-1)) (fun _ _=>Nat.zero_le _) (mem_univ j)))) _

theorem repeat_degree {m:J→₀ℕ} (occ:occupied m) (rep:m≠ones J):Fintype.card J<m.degree:=by
  have h:=repeat_lower (fun _:J=>1) 1 (fun _=>le_rfl) occ rep
  simpa [volume,weighted,Finsupp.degree_eq_sum,Nat.lt_iff_add_one_le] using h

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.mix_polynomial
#print axioms Paper7.GlobalSlot.repeat_lower
