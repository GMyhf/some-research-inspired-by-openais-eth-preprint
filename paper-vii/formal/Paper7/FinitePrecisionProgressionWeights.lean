import Paper7.FinitePrecisionProgressionNewton

/-! Exact dyadic content of the progression Newton weights and the
sharp integral-representation test for a scaled endpoint indicator. -/

namespace Paper7.ProgressionNewton

open FinitePrecision MvPolynomial
open scoped Classical BigOperators

theorem integer_congruence_iff_gcd (d m z : ℕ) :
    (∃b : ℤ,(d:ℤ)*b≡(z:ℤ) [ZMOD (m:ℤ)]) ↔ d.gcd m∣z := by
  constructor
  · rintro ⟨b,hb⟩
    have gd : (d.gcd m:ℤ)∣(d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d m
    have gm : (d.gcd m:ℤ)∣(m:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d m
    have ht:=dvd_add (dvd_mul_of_dvd_left gd b) (gm.trans hb.dvd)
    apply Int.natCast_dvd_natCast.mp
    convert ht using 1
    ring
  · rintro ⟨u,rfl⟩
    refine ⟨Nat.gcdA d m*u,?_⟩
    simpa only [Nat.cast_mul,mul_assoc] using (Int.gcd_a_modEq d m).mul_right (u:ℤ)

theorem gcd_two_power {d : ℕ} (positive : d≠0) (p : ℕ) :
    d.gcd (2^p)=2^min (d.factorization 2) p := by
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right d (2^p))
  have hf : (d.gcd (2^p)).factorization 2=min (d.factorization 2) p := by
    rw [Nat.factorization_gcd positive (by positivity),Finsupp.inf_apply,
      Nat.factorization_pow_self Nat.prime_two]
  rw [hj,Nat.factorization_pow_self Nat.prime_two] at hf
  rw [hj,hf]

theorem power_congruence_iff (d p : ℕ) (positive : d≠0) :
    (∃b : ℤ,(d:ℤ)*b≡(2:ℤ)^p [ZMOD (2:ℤ)^(p+1)]) ↔ d.factorization 2≤p := by
  have casts := integer_congruence_iff_gcd d (2^(p+1)) (2^p)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at casts
  rw [casts,gcd_two_power positive,
    Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : (2:ℕ)^p≠0),
    Nat.factorization_pow_self Nat.prime_two]
  omega

def weight (c n : ℕ) : ℕ := 2^(c*n)*n.factorial
def cost (c n : ℕ) : ℕ := c*n+factOrder n

theorem weight_positive (c n : ℕ) : weight c n≠0 :=
  mul_ne_zero (by positivity) (Nat.factorial_ne_zero n)

theorem weight_order (c n : ℕ) : (weight c n).factorization 2=cost c n := by
  rw [weight,Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero n),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two]
  rfl

theorem cost_mono (c : ℕ) : Monotone (cost c) := by
  intro n m hm
  exact Nat.add_le_add (Nat.mul_le_mul_left c hm) (factOrder_mono hm)

theorem weight_cast (c n : ℕ) : (weight c n:ℤ)=((2:ℤ)^c)^n*(n.factorial:ℤ) := by
  simp only [weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem represented_scaled (r : ℤ) (c N p : ℕ) (f : UnaryBox N→ℤ)
    (enough : cost c (N-1)≤p) : Represented r ((2:ℤ)^c) N (p+1) (fun x=>(2:ℤ)^p*f x) := by
  apply (criterion _ _ _ _ _).mpr
  intro i
  have small : (i ()).val≤N-1 := by have h : (i ()).val<N := (i ()).isLt;omega
  have cap : (weight c (i ()).val).factorization 2≤p := by
    rw [weight_order];exact (cost_mono c small).trans enough
  obtain ⟨b,hb⟩:=(power_congruence_iff _ p (weight_positive c (i ()).val)).mpr cap
  refine ⟨b*mixedDifference f i,?_⟩
  rw [mixedDifference_scale,←weight_cast,←mul_assoc]
  exact hb.mul_right _

theorem endpoint_iff (r : ℤ) (c n p : ℕ) :
    Represented r ((2:ℤ)^c) (n+1) (p+1)
      (fun x : UnaryBox (n+1)=>(2:ℤ)^p*∏i : Unit,binomial (x i) (Fin.last n)) ↔ cost c n≤p := by
  constructor
  · intro h
    let last : UnaryBox (n+1) := fun _=>Fin.last n
    obtain ⟨b,hb⟩:=(criterion _ _ _ _ _).mp h last
    rw [mixedDifference_scale,mixedDifference_binomial,if_pos rfl,mul_one] at hb
    have h : (weight c n).factorization 2≤p :=
      (power_congruence_iff _ p (weight_positive c n)).mp ⟨b,by simpa only [weight_cast,last,Fin.val_last] using hb⟩
    simpa only [weight_order] using h
  · intro h
    exact represented_scaled r c (n+1) p _ (by simpa only [Nat.add_sub_cancel] using h)

theorem translate (r d : ℤ) (N w : ℕ) (f : UnaryBox N→ℤ) (P : MvPolynomial Unit ℤ) :
    Represented r d N w (fun x=>f x+eval (fun _=>r+d*(x ()).val) P) ↔ Represented r d N w f := by
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨Q-P,fun x=>?_⟩
    simpa only [map_sub,add_sub_cancel_right] using (hQ x).sub (Int.ModEq.refl (eval (fun _=>r+d*(x ()).val) P))
  · rintro ⟨Q,hQ⟩
    exact ⟨Q+P,fun x=>by simpa only [map_add] using (hQ x).add (Int.ModEq.refl (eval (fun _=>r+d*(x ()).val) P))⟩

theorem neg (r d : ℤ) (N w : ℕ) (f : UnaryBox N→ℤ) :
    Represented r d N w (fun x=>-f x) ↔ Represented r d N w f := by
  constructor <;> rintro ⟨P,hP⟩ <;> refine ⟨-P,fun x=>?_⟩ <;> simpa only [map_neg,neg_neg] using (hP x).neg

#print axioms power_congruence_iff
#print axioms represented_scaled
#print axioms endpoint_iff

end Paper7.ProgressionNewton
