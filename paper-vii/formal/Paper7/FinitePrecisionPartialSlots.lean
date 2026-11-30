import Paper7.FinitePrecisionSlotCoefficient
import Paper7.FinitePrecisionRadixPolynomial
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! One coordinate per slot. The numerical inputs are the genuine union
of sparse two-node boxes, and all divisors of a tested monomial are
themselves tested. -/

namespace Paper7.PartialSlots

open Finset MvPolynomial
open scoped BigOperators

variable {I J R:Type} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]

def Partial (slot:I→J) (α:I→₀ℕ) : Prop := ∀v, (∑i with slot i=v,α i)≤1

def Allowed (slot:I→J) (v:I→Bool) : Prop :=
  ∀j,(∑i with slot i=j,if v i then 1 else 0)≤1

omit [Fintype J] in
theorem downward (slot:I→J) {α β:I→₀ℕ} (h:Partial slot α) (sub:β≤α) : Partial slot β :=
  fun v=>(sum_le_sum (fun i _=>sub i)).trans (h v)

omit [Fintype J] in
theorem exponent_le (slot:I→J) {α:I→₀ℕ} (h:Partial slot α) (i:I) : α i≤1 :=
  (single_le_sum (fun j _=>Nat.zero_le (α j)) (show i∈univ.filter (fun j=>slot j=slot i) by simp)).trans (h _)

theorem degree_le (slot:I→J) {α:I→₀ℕ} (h:Partial slot α) : α.degree≤Fintype.card J := by
  rw [Finsupp.degree_eq_sum,←Finset.sum_fiberwise univ slot (fun i=>α i)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (fun j _=>h j)

/-- Recover each ordinary partial slot monomial, even at unlimited
formal degree, over any integral domain with a nonzero uniformizer. -/
theorem coefficient [IsDomain R] (slot:I→J) (π c:R) (hπ:π≠0) (hc:IsUnit c)
    (b p:ℕ) (hb:0<b) (hp:b*Fintype.card J+1≤p) (P Q:MvPolynomial I R)
    (samples:∀v:I→Bool,Allowed slot v→
      π^p∣eval (fun i=>if v i then π^b*c else 0) P-eval (fun i=>if v i then π^b*c else 0) Q)
    (α:I→₀ℕ) (h:Partial slot α) : π∣coeff α P-coeff α Q := by
  classical
  let nodes (i:I) (u:Fin (α i+1)) : R := if u.val=0 then 0 else c
  have units (i:I) (u v:Fin (α i+1)) (hne:u≠v) : IsUnit (nodes i u-nodes i v) := by
    have hbound:=exponent_le slot h i
    have hu:=u.isLt
    have hv:=v.isLt
    have hneq:u.val≠v.val:=fun eq=>hne (Fin.ext eq)
    by_cases z:u.val=0
    · have vne:v.val≠0:=by omega
      simpa only [nodes,if_pos z,if_neg vne,zero_sub] using hc.neg
    · have vz:v.val=0:=by omega
      simpa only [nodes,if_neg z,if_pos vz,sub_zero] using hc
  have hdeg : (∑i,α i)≤Fintype.card J := (Finsupp.degree_eq_sum α) ▸ degree_le slot h
  apply ScaledGridTransfer.coefficient_from_separated_box α nodes units π hπ b hb p
    ((Nat.add_le_add_right (Nat.mul_le_mul_left b hdeg) 1).trans hp)
  intro u
  let mask (i:I):=decide ((u i).val≠0)
  have allow:Allowed slot mask := by
    intro v
    apply le_trans _ (h v)
    apply sum_le_sum
    intro i _
    change (if decide ((u i).val≠0)=true then 1 else 0)≤_
    simp only [decide_eq_true_eq]
    have hh:=(u i).isLt
    split <;> omega
  have pts : (fun i=>π^b*nodes i (u i))=(fun i=>if mask i then π^b*c else 0) := by
    funext i
    change π^b*(if (u i).val=0 then 0 else c)=(if decide ((u i).val≠0)=true then _ else _)
    simp only [decide_eq_true_eq]
    by_cases eq:(u i).val=0
    · rw [if_pos eq,if_neg (not_not_intro eq),mul_zero]
    · rw [if_neg eq,if_pos eq]
  rw [pts]
  exact samples mask allow

omit [Fintype J] in
theorem polynomial_mul (slot:I→J) (P Q K:MvPolynomial I R)
    (agree:∀β,Partial slot β→coeff β P=coeff β Q) (α:I→₀ℕ) (h:Partial slot α) :
    coeff α (P*K)=coeff α (Q*K) := by
  classical
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro v hv
  have le : v.1≤α := by
    intro i
    have e:=DFunLike.congr_fun (mem_antidiagonal.mp hv) i
    rw [Finsupp.add_apply] at e
    omega
  rw [agree _ (downward slot h le)]

omit [Fintype J] in
theorem series_mul (slot:I→J) (P Q K:MvPowerSeries I R)
    (agree:∀β,Partial slot β→MvPowerSeries.coeff β P=MvPowerSeries.coeff β Q)
    (α:I→₀ℕ) (h:Partial slot α) :
    MvPowerSeries.coeff α (P*K)=MvPowerSeries.coeff α (Q*K) := by
  classical
  rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
  apply sum_congr rfl
  intro v hv
  have le : v.1≤α := by
    intro i
    have e:=DFunLike.congr_fun (mem_antidiagonal.mp hv) i
    rw [Finsupp.add_apply] at e
    omega
  rw [agree _ (downward slot h le)]

omit [Fintype I] in
theorem positive_power (P:MvPolynomial I R) (h0:coeff 0 P=0) (k:ℕ) (α:I→₀ℕ)
    (h:α.degree<k) : coeff α (P^k)=0 := by
  classical
  induction k generalizing α with
  | zero=>omega
  | succ k ih=>
    rw [pow_succ,coeff_mul]
    apply sum_eq_zero
    intro v hv
    have e:=congrArg Finsupp.degree (mem_antidiagonal.mp hv)
    rw [Finsupp.degree_add] at e
    by_cases vz:v.2=0
    · rw [vz,h0,mul_zero]
    · have hh:v.2.degree≠0:=fun hz=>vz ((Finsupp.degree_eq_zero_iff _).mp hz)
      rw [ih _ (by omega),zero_mul]

#print axioms coefficient
#print axioms polynomial_mul
#print axioms series_mul
#print axioms positive_power

end Paper7.PartialSlots
