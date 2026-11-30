import Paper7.FinitePrecisionWord
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-! Exact cancellation for the printed complete dyadic Cauchy grid.
The self factor is treated uniformly by assigning it the full period. -/

namespace Paper7.NativeCauchy

open FinitePrecision
open scoped BigOperators

variable {m:ℕ}

def gap (t q:Word m) : ℤ := (t.val:ℤ)-q.val
def content (t q:Word m) : ℕ := (t-q).val.gcd (2^m)
def oddGap (t q:Word m) : ℤ := gap t q/content t q
def slope (t q:Word m) : ℕ := 2^m/content t q

theorem content_gcd (t q:Word m) : content t q=(gap t q).gcd (2^m:ℕ) := by
  have e : ((gap t q:ℤ):Word m)=t-q := by simp [gap]
  have he:=ZMod.val_intCast (n:=2^m) (gap t q)
  rw [e] at he
  rw [content,←Int.gcd_natCast_natCast,he,Int.gcd_emod]

theorem content_pos (t q:Word m) : 0<content t q :=
  Nat.gcd_pos_of_pos_right _ (Nat.two_pow_pos _)

theorem content_dvd_period (t q:Word m) : content t q∣2^m := Nat.gcd_dvd_right ..

theorem content_dvd_gap (t q:Word m) : (content t q:ℤ)∣gap t q := by
  rw [content_gcd];exact Int.gcd_dvd_left ..

theorem gap_split (t q:Word m) : (content t q:ℤ)*oddGap t q=gap t q :=
  Int.mul_ediv_cancel' (content_dvd_gap t q)

theorem period_split (t q:Word m) : content t q*slope t q=2^m := by
  rw [slope,Nat.mul_div_cancel' (content_dvd_period t q)]

@[simp] theorem content_self (t:Word m) : content t t=2^m := by simp [content]

theorem content_lt {t q:Word m} (h:t≠q) : content t q<2^m := by
  have hp:0<(t-q).val := Nat.pos_of_ne_zero (by simpa [sub_eq_zero] using h)
  exact (Nat.gcd_le_left _ hp).trans_lt (t-q).val_lt

theorem slope_even {t q:Word m} (h:t≠q) : 2∣slope t q := by
  have hc:=content_lt h
  have e:=period_split t q
  have hz:1<slope t q := by
    by_contra! hz
    have hh:=Nat.mul_le_mul_left (content t q) hz
    omega
  obtain ⟨k,_,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (Nat.div_dvd_of_dvd (content_dvd_period t q))
  change slope t q=2^k at he
  rw [he] at hz ⊢
  exact dvd_pow_self _ (by rintro rfl;simp at hz)

theorem oddGap_odd {t q:Word m} (h:t≠q) : Odd (oddGap t q) := by
  apply Int.not_even_iff_odd.mp
  intro he
  have hp:=content_pos t q
  rw [content_gcd] at hp
  have hg:=Int.gcd_div_gcd_div_gcd hp
  rw [←content_gcd t q] at hg
  have hr : (((2^m:ℕ):ℤ)/(content t q:ℤ))=(slope t q:ℤ) := by rw [slope,Int.natCast_ediv]
  rw [hr] at hg
  have hd: (2:ℤ)∣(slope t q:ℤ) := by exact_mod_cast slope_even h
  have hl:=Int.dvd_gcd (c:=2) he.two_dvd hd
  change 2∣(gap t q/(content t q:ℤ)).gcd (slope t q:ℤ) at hl
  rw [hg] at hl
  omega

def omitted (t d:Word m) := ∏q∈Finset.univ.erase d,content t q

theorem total_content (t u:Word m) : (∏q,content t q)=∏q,content u q := by
  let f:=fun x:Word m=>x.val.gcd (2^m)
  exact ((Equiv.subLeft t).prod_comp f).trans ((Equiv.subLeft u).prod_comp f).symm

theorem omitted_split (t d center:Word m) :
    omitted t d=slope t d*omitted center center := by
  have he:=total_content t center
  rw [←Finset.mul_prod_erase Finset.univ (content t) (Finset.mem_univ d),
    ←Finset.mul_prod_erase Finset.univ (content center) (Finset.mem_univ center),content_self] at he
  apply Nat.eq_of_mul_eq_mul_left (content_pos t d)
  simpa only [omitted,←Nat.mul_assoc,period_split] using he

def denominator (center:Word m) := ∏q∈Finset.univ.erase center,gap center q
def oddDen (center:Word m) := ∏q∈Finset.univ.erase center,oddGap center q

theorem denominator_split (center:Word m) :
    denominator center=(omitted center center:ℤ)*oddDen center := by
  simp only [denominator,omitted,oddDen,Nat.cast_prod,←Finset.prod_mul_distrib,gap_split]

theorem denominator_odd_part (center:Word m) : Odd (oddDen center) := by
  unfold oddDen
  exact Finset.prod_induction _ _ (fun _ _ a b=>a.mul b) odd_one
    (fun i hi=>oddGap_odd (Ne.symm (Finset.mem_erase.mp hi).1))

#print axioms oddGap_odd
#print axioms total_content
#print axioms omitted_split
#print axioms denominator_split
#print axioms denominator_odd_part

end Paper7.NativeCauchy
