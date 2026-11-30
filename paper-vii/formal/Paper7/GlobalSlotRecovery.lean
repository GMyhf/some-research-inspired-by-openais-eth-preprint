import Paper7.GlobalSlotDifference

/-! Recovery from numerical corner errors and a pole budget on precisely
those coefficients which survive the signed sum with a repeated power.
Both precision losses may be signed. The characteristic-zero valued field
and its normalization are explicit parameters. -/
noncomputable section
namespace Paper7.GlobalSlot
open MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J F:Type} [Fintype J] [Field F]

theorem two_ne (v:Val (K:=F)) (normal:v 2=1):(2:F)≠0:=by
  intro e;rw [e,v.map_zero] at normal;exact WithTop.top_ne_coe normal

def repeats (h:J→ℕ) (P:MvPolynomial J F):F:=
  ∑m∈P.support,if occupied m ∧ m≠ones J then coeff m P*(2:F)^weighted h m else 0

theorem split_mix (h:J→ℕ) (P:MvPolynomial J F):
    mix (fun u=>eval (point h u) P)=coeff (ones J) P*2^volume h+repeats h P:=by
  have e:(∑m∈P.support,if m=ones J then coeff m P*(2:F)^volume h else 0)=coeff (ones J) P*2^volume h:=by
    rw [sum_ite_eq'];split_ifs with ht
    · rfl
    · rw [notMem_support_iff.mp ht,zero_mul]
  rw [mix_polynomial,←e,repeats,←sum_add_distrib];apply sum_congr rfl;intro m _
  by_cases eq_:m=ones J
  · subst m;simp [volume_ones,occupied]
  · by_cases occ:occupied m <;>simp [eq_,occ]

def RepeatedPole (v:Val (K:=F)) (lam:ℤ) (P:MvPolynomial J F):Prop:=
  ∀m∈P.support,occupied m→m≠ones J→At v (-lam) (coeff m P)

theorem tail_level (v:Val (K:=F)) (normal:v 2=1) (h:J→ℕ) (floor:ℕ) (small:∀j,floor≤h j)
    (lam:ℤ) (P:MvPolynomial J F) (pole:RepeatedPole v lam P):
    At v ((volume h:ℤ)+floor-lam) (repeats h P):=by
  apply v.map_le_sum;intro m hm;split_ifs with occ
  · have step:=repeat_lower h floor small occ.1 occ.2
    have value_:At v (weighted h m:ℤ) ((2:F)^weighted h m):=(pow_value v normal _).ge
    exact at_mono v (by exact_mod_cast (show (volume h:ℤ)+floor-lam≤ -lam+(weighted h m:ℤ) by omega)) (at_mul v (pole m hm occ.1 occ.2) value_)
  · exact at_zero v _

theorem wgt_integral (v:Val (K:=F)) (u:J→Bool):At v 0 (wgt u):=by
  let c (j:J):F:=if u j then 1 else -1
  have h (s:Finset J):At v 0 (∏j∈s,c j):=by
    induction s using Finset.induction_on with
    | empty=>simp [At]
    | insert i s hi ih=>
      rw [prod_insert hi]
      have hh:At v 0 (c i):=by dsimp [c];split <;>simp [At]
      simpa only [Int.add_zero] using at_mul v hh ih
  exact h univ

theorem sample_diff (v:Val (K:=F)) (p:ℤ) (a b:(J→Bool)→F) (samples:∀u,Error v p (a u) (b u)):
    Error v p (mix a) (mix b):=by
  change At v p (mix a-mix b);rw [←mix_diff];apply v.map_le_sum;intro u _
  simpa only [Int.zero_add] using at_mul v (wgt_integral v u) (samples u)

theorem recover (v:Val (K:=F)) (normal:v 2=1) (h:J→ℕ) (floor:ℕ) (small:∀j,floor≤h j)
    (p lam:ℤ) (P:MvPolynomial J F) (T:F) (pole:RepeatedPole v lam P)
    (samples:∀u,Error v p (eval (point h u) P) (eval (point h u) (monomial (ones J) T))):
    Error v (min (p-volume h) ((floor:ℤ)-lam)) (coeff (ones J) P) T:=by
  let k:=min (p-volume h) ((floor:ℤ)-lam)
  have diff_:=sample_diff v p _ _ samples
  change At v p (mix _-mix _) at diff_;rw [split_mix,mono_top] at diff_
  have tail:=tail_level v normal h floor small lam P pole
  have kp:(volume h:ℤ)+k≤p:=by dsimp [k];omega
  have kt:(volume h:ℤ)+k≤(volume h:ℤ)+floor-lam:=by dsimp [k];omega
  have together:=at_add v (at_mono v kp diff_) (at_neg v (at_mono v kt tail))
  have eq_:coeff (ones J) P*2^volume h+repeats h P-T*2^volume h+-repeats h P=(coeff (ones J) P-T)*2^volume h:=by ring
  rw [eq_] at together
  have div_:=at_div v together (pow_value v normal (volume h))
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (two_ne v normal))] at div_
  simpa only [add_sub_cancel_left] using div_

theorem bounded_degree (h:J→ℕ) (P:MvPolynomial J F) (deg:∀m∈P.support,m.degree≤Fintype.card J):
    mix (fun u=>eval (point h u) P)=coeff (ones J) P*2^volume h:=by
  rw [split_mix];suffices repeats h P=0 by rw [this,add_zero]
  apply sum_eq_zero;intro m hm;rw [if_neg];intro both;exact (Nat.not_lt_of_ge (deg m hm)) (repeat_degree both.1 both.2)

theorem recover_degree (v:Val (K:=F)) (normal:v 2=1) (h:J→ℕ) (p:ℤ)
    (P:MvPolynomial J F) (T:F) (deg:∀m∈P.support,m.degree≤Fintype.card J)
    (samples:∀u,Error v p (eval (point h u) P) (eval (point h u) (monomial (ones J) T))):
    Error v (p-volume h) (coeff (ones J) P) T:=by
  have diff_:=sample_diff v p _ _ samples
  change At v p (mix _-mix _) at diff_;rw [bounded_degree h P deg,mono_top,←sub_mul] at diff_
  have div_:=at_div v diff_ (pow_value v normal (volume h));rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (two_ne v normal))] at div_;exact div_

theorem common_pole (v:Val (K:=F)) (normal:v 2=1) (lam:ℤ) (P:MvPolynomial J F)
    (pole:∀m,At v 0 (coeff m (C ((2:F)^lam)*P))):RepeatedPole v lam P:=by
  intro m _ _ _;have h:=pole m;rw [coeff_C_mul,mul_comm] at h;have z:=at_div v h (zpow_value v normal lam);rw [mul_div_cancel_right₀ _ (zpow_ne_zero _ (two_ne v normal))] at z
  simpa only [Int.zero_sub] using z

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.recover
#print axioms Paper7.GlobalSlot.recover_degree
