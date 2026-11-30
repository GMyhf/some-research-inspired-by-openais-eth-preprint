import Paper7.FinitePrecisionNativeKernel
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every retained odd node of the original tapered Hermite recovery has
a genuinely nonintegral origin multiplier. The proof uses the common
dyadic content of the complete Cauchy mesh. -/

namespace Paper7.NativePole

open FinitePrecision NativeCauchy Finset
open scoped BigOperators

variable {m : ℕ}

def punctured (o t : Word m) := (univ.erase o).erase t

def level (o q : Word m) := padicValInt 2 (gap o q)

def taper (o : Word m) (h u : ℕ) (q : Word m) := h*(u-level o q)

noncomputable def originMultiplier (o t : Word m) (h u : ℕ) : ℚ :=
  ∏q∈punctured o t,(((gap o q:ℤ):ℚ)/(gap t q:ℤ))^(taper o h u q)

theorem gap_ne {a b : Word m} (h : a≠b) : gap a b≠0 := by
  intro hz; apply h; apply ZMod.val_injective; unfold gap at hz; omega

private theorem odd_not_dvd {z:ℤ} (h : Odd z) : ¬(2:ℤ)∣z := by obtain ⟨n,hn⟩ := h; omega

theorem level_odd {a b : Word m} (h : Odd (gap a b)) : level a b=0 :=
  padicValInt.eq_zero_of_not_dvd (by simpa using odd_not_dvd h)

private theorem valProd {U : Type} (S : Finset U) (x : U→ℚ) (h : ∀i∈S,x i≠0) :
    padicValRat 2 (∏i∈S,x i)=∑i∈S,padicValRat 2 (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,padicValRat.mul (h _ (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun j hj => h j (mem_insert_of_mem hj))),ih (fun j hj => h j (mem_insert_of_mem hj))]

private theorem den_val (o : Word m) : padicValRat 2 (denominator o:ℚ)=∑q∈univ.erase o,(level o q:ℤ) := by
  rw [denominator,Int.cast_prod,valProd]
  · simp only [padicValRat.of_int,level]
  · intro q h; exact_mod_cast gap_ne (Ne.symm (mem_erase.mp h).1)

private theorem shared_val (o t : Word m) : padicValRat 2 (denominator t:ℚ)=padicValRat 2 (denominator o:ℚ) := by
  have ds (w : Word m) : padicValRat 2 (denominator w:ℚ)=padicValRat 2 (omitted w w:ℕ) := by
    rw [denominator_split,Int.cast_mul,Int.cast_natCast,padicValRat.mul, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by simpa using odd_not_dvd (denominator_odd_part w))]
    · simp
    · exact_mod_cast (prod_ne_zero_iff.mpr (fun q _ => (content_pos w q).ne') : omitted w w ≠ 0)
    · exact_mod_cast (show oddDen w≠0 from fun e => odd_not_dvd (denominator_odd_part w) (e ▸ dvd_zero _))
  have same : omitted t t=omitted o o := by simpa [slope] using omitted_split t t o
  rw [ds,ds,same]

theorem reference (o t : Word m) (diff : o≠t) :
    (∑q∈punctured o t,((level o q:ℤ)-(level t q:ℤ)))=0 := by
  have ho := den_val o
  have ht := den_val t
  have he := shared_val o t
  have h1 : t∈(univ:Finset (Word m)).erase o := mem_erase.mpr ⟨diff.symm,mem_univ _⟩
  have h2 : o∈(univ:Finset (Word m)).erase t := mem_erase.mpr ⟨diff,mem_univ _⟩
  rw [←add_sum_erase _ _ h1] at ho
  rw [←add_sum_erase _ _ h2,show ((univ:Finset (Word m)).erase t).erase o=(univ.erase o).erase t from by ext j; simp [and_comm]] at ht
  have lev : level o t=level t o := by
    change padicValNat 2 (gap o t).natAbs=padicValNat 2 (gap t o).natAbs
    rw [show gap o t= -gap t o from by simp [gap],Int.natAbs_neg]
  rw [punctured,sum_sub_distrib]
  omega

theorem origin_valuation (o t : Word m) (h u : ℕ) :
    padicValRat 2 (originMultiplier o t h u)=
      ∑q∈punctured o t,(taper o h u q:ℤ)*((level o q:ℤ)-(level t q:ℤ)) := by
  have H (q : Word m) (hq : q∈punctured o t) : (gap o q:ℚ)≠0 ∧ (gap t q:ℚ)≠0 := by
    constructor
    · exact_mod_cast gap_ne (Ne.symm (mem_erase.mp (mem_erase.mp hq).2).1)
    · exact_mod_cast gap_ne (Ne.symm (mem_erase.mp hq).1)
  rw [originMultiplier,valProd (h:=fun q hq => pow_ne_zero _ (div_ne_zero (H q hq).1 (H q hq).2))]
  apply sum_congr rfl
  intro q hq
  rw [padicValRat.pow (div_ne_zero (H q hq).1 (H q hq).2),padicValRat.div (H q hq).1 (H q hq).2,
    padicValRat.of_int,padicValRat.of_int]
  rfl

theorem odd_pole (o t : Word m) (h u : ℕ) (hh : 0<h) (hu : 0<u) (odd : Odd (gap t o))
    (witness : ∃q∈punctured o t,0<level o q) : padicValRat 2 (originMultiplier o t h u)<0 := by
  classical
  have diff : o≠t := by rintro rfl; simp [gap] at odd
  let D (q:Word m) := (level o q:ℤ)-(level t q:ℤ)
  let compare (q:Word m) := (taper o h u q:ℤ)*D q
  have high {q:Word m} (hq : 0<level o q) : level t q=0 := by
    have even : Even (gap o q) := Int.not_odd_iff_even.mp (fun ho => hq.ne' (level_odd ho))
    apply level_odd
    rw [show gap t q=gap t o+gap o q from by simp [gap]]
    exact odd.add_even even
  have bound (q:Word m) (hq : 0<level o q) : compare q<(h*u:ℕ)*D q := by
    have pos : 0<D q := by dsimp [D]; rw [high hq]; simp; exact hq
    apply mul_lt_mul_of_pos_right _ pos
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (show u-level o q<u by omega) hh
  have weak (q:Word m) : compare q≤(h*u:ℕ)*D q := by
    by_cases hz : level o q=0
    · simp [compare,taper,hz]
    · exact (bound q (Nat.pos_of_ne_zero hz)).le
  obtain ⟨q,hq,hpos⟩ := witness
  have strict := sum_lt_sum (s:=punctured o t) (fun j _ => weak j) ⟨q,hq,bound q hpos⟩
  rw [origin_valuation]
  change (∑q∈punctured o t,compare q)<0
  apply strict.trans_eq
  rw [←mul_sum,show (∑q∈punctured o t,D q)=0 from reference o t diff,mul_zero]

/-- On the actual centered mesh of length 2^(a+1), its left endpoint is
a nonzero even point as soon as a≥1, providing the strict witness. -/
theorem actual_odd_pole {a h u : ℕ} (ha : 0<a) (hh : 0<h) (hu : 0<u)
    (t : Word (a+1)) (odd : Odd (gap t ((2^a:ℕ):Word (a+1)))) :
    padicValRat 2 (originMultiplier ((2^a:ℕ):Word (a+1)) t h u)<0 := by
  let o : Word (a+1) := ((2^a:ℕ):Word (a+1))
  have hv : o.val=2^a := ZMod.val_natCast_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos a; omega)
  have gap0 : gap o 0=((2^a:ℕ):ℤ) := by simp [gap,hv]
  have lp : 0<level o 0 := by
    rw [level,gap0]; change 0<padicValNat 2 (2^a)
    rw [padicValNat.pow _ (by decide),padicValNat.self (by decide)]; simpa
  apply odd_pole o t h u hh hu odd
  refine ⟨0,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,lp⟩
  · rintro rfl
    have h0 : gap 0 o= -((2^a:ℕ):ℤ) := by simp [gap,hv]
    rw [h0] at odd
    have hd : (2:ℤ)∣ -((2^a:ℕ):ℤ) := by simp only [dvd_neg]; exact_mod_cast dvd_pow_self 2 ha.ne'
    exact odd_not_dvd odd hd
  · intro ho; rw [←ho] at lp; simp [level,gap] at lp

#print axioms origin_valuation
#print axioms odd_pole
#print axioms actual_odd_pole

end Paper7.NativePole
