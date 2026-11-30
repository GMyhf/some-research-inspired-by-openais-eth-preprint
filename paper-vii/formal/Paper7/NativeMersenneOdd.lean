import Paper7.NativeMersenneRationals

/-! Units in the actual rational localization at two, with explicit odd
numerator/denominator witnesses for every source operation. -/
namespace Paper7.NativeMersenne
open scoped BigOperators
theorem odd_int {n:ℤ} (h:Odd n):oddFraction (n:ℚ):=⟨n,1,h,by decide,by simp⟩
theorem odd_one :oddFraction 1:=by simpa only [Int.cast_one] using odd_int (show Odd (1:ℤ) by decide)

theorem odd_integer_ne_zero {a:ℤ} (h:Odd a):a≠0:=by obtain ⟨j,k⟩:=h;omega

theorem odd_nonzero {x:ℚ} (h:oddFraction x):x≠0:=by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  exact div_ne_zero (by exact_mod_cast odd_integer_ne_zero ha) (by exact_mod_cast odd_integer_ne_zero hb)

theorem odd_order {x:ℚ} (h:oddFraction x):padicValRat 2 x=0:=by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  have ai:¬(2:ℤ)∣a:=by obtain ⟨j,h⟩:=ha;omega
  have bi:¬(2:ℤ)∣b:=by obtain ⟨j,h⟩:=hb;omega
  rw [padicValRat.div (by exact_mod_cast odd_integer_ne_zero ha) (by exact_mod_cast odd_integer_ne_zero hb)]
  simp only [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (p:=2) ai,
    padicValInt.eq_zero_of_not_dvd (p:=2) bi,sub_self]

theorem odd_mul {x y:ℚ} (a:oddFraction x) (b:oddFraction y):oddFraction (x*y):=by
  obtain ⟨p,q,hp,hq,rfl⟩:=a;obtain ⟨r,s,hr,hs,rfl⟩:=b
  exact ⟨p*r,q*s,hp.mul hr,hq.mul hs,by push_cast;ring⟩

theorem odd_inv {x:ℚ} (h:oddFraction x):oddFraction x⁻¹:=by
  obtain ⟨p,q,hp,hq,rfl⟩:=h
  exact ⟨q,p,hq,hp,inv_div ..⟩

theorem odd_pow {x:ℚ} (h:oddFraction x) (n:ℕ):oddFraction (x^n):=by
  induction n with
  | zero=>simpa using odd_one
  | succ n ih=>exact pow_succ x n ▸ odd_mul ih h

theorem odd_prod {I:Type*} (s:Finset I) (f:I→ℚ) (h:∀i∈s,oddFraction (f i)):
    oddFraction (∏i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using odd_one
  | insert i s hi ih=>
    rw [Finset.prod_insert hi];exact odd_mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.odd_prod
