import Paper7.FinitePrecisionMenuParity

/-! The two signed adjacent complete-grid derivative ratios, computed
before mapping to a ring of finite working precision. -/

namespace Paper7.MeshRatio

open FinitePrecision NativeCauchy NativePackets Finset
open scoped BigOperators

variable {m a:ℕ} {R:Type} [CommRing R]

def fact (t q:Word m):ℤ:=if q=t then 1 else gap t q

theorem product (t:Word m) : denominator t=∏q,fact t q := by
  classical
  rw [←mul_prod_erase univ (fact t) (mem_univ t)]
  simp only [fact,↓reduceIte,one_mul,denominator]
  apply prod_congr rfl;intro q h
  rw [if_neg (mem_erase.mp h).1]

def last (m:ℕ):Word m:=((2^m-1:ℕ):Word m)

theorem last_val : (last m).val=2^m-1 := by
  rw [last,ZMod.val_natCast,Nat.mod_eq_of_lt (by have h:=Nat.two_pow_pos m;omega)]

theorem successor (t:Word m) (ht:t.val+1<2^m) : (t+1).val=t.val+1 := by
  have n1 : 1<2^m:=by omega
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt n1,Nat.mod_eq_of_lt ht]

theorem last_succ : last m+1=0 := by
  unfold last
  conv_lhs => rhs;rw [←Nat.cast_one]
  rw [←Nat.cast_add,show 2^m-1+1=2^m by have h:=Nat.two_pow_pos m;omega]
  exact ZMod.natCast_self _

/-- Moving both grid indices one place cancels every factor except the
one numerical column that wraps from the upper endpoint to zero. -/
theorem adjacent (t:Word m) (ht:t.val+1<2^m) :
    (((2^m:ℕ):ℤ)-1-t.val)*denominator (t+1)=-(t.val+1:ℤ)*denominator t := by
  classical
  have val:=successor t ht
  have ne:last m≠t:=by intro e;have h:=congrArg ZMod.val e;rw [last_val] at h;omega
  have eg:=Equiv.prod_comp (Equiv.addRight (1:Word m)) (fact (t+1))
  change (∏q,fact (t+1) (q+1))=∏q,fact (t+1) q at eg
  have rest : (∏q∈univ.erase (last m),fact (t+1) (q+1))=∏q∈univ.erase (last m),fact t q := by
    apply prod_congr rfl;intro q h
    have step:q.val+1<2^m:=by
      have hn:= (mem_erase.mp h).1
      have bound:=ZMod.val_lt q
      have e:q.val≠2^m-1:=fun e=>hn (ZMod.val_injective _ (e.trans last_val.symm))
      omega
    simp only [fact,add_left_inj,gap,successor q step,val,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]
  have qa : fact (t+1) (last m+1)=(t.val:ℤ)+1:=by
    rw [last_succ,fact,if_neg (by intro e;have h:=congrArg ZMod.val e;rw [ZMod.val_zero,val] at h;omega)]
    simp [gap,val]
  have qb : fact t (last m)=(t.val:ℤ)-(((2^m:ℕ):ℤ)-1):=by
    rw [fact,if_neg ne,gap,last_val,Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one]
  rw [product,←eg,product,←mul_prod_erase univ (fun q=>fact (t+1) (q+1)) (mem_univ (last m)),
    ←mul_prod_erase univ (fact t) (mem_univ (last m)),qa,qb,rest]
  ring

theorem omitted_const (t c:Word m) : omitted t t=omitted c c := by
  rw [omitted_split t t c,NativeCauchy.slope,content_self,Nat.div_self (Nat.two_pow_pos _),one_mul]

theorem omitted_positive (t:Word m) : 0<omitted t t := Finset.prod_pos fun _ _=>content_pos ..

theorem odd_adjacent (t:Word m) (ht:t.val+1<2^m) :
    (((2^m:ℕ):ℤ)-1-t.val)*oddDen (t+1)=-(t.val+1:ℤ)*oddDen t := by
  have h:=adjacent t ht
  rw [denominator_split,denominator_split,omitted_const (t+1) t] at h
  exact mul_left_cancel₀ (show (omitted t t:ℤ)≠0 by exact_mod_cast (omitted_positive t).ne') (by linear_combination h)

theorem diagonal (center t:Word m) :
    probe R center t t 0=Ring.inverse (oddDen center:R)*(oddDen t:R) := by
  simp only [probe,mul_zero,add_zero,NativeCauchy.slope,content_self,Nat.div_self (Nat.two_pow_pos _),Nat.cast_one,
    mul_one,oddDen,Int.cast_prod]

theorem offDiagonal (center t i:Word m) (ne:t≠i) : probe R center t i 0=0 := by
  rw [probe]
  have h: (∏q∈univ.erase i,((oddGap t q:R)+(slope t q:R)*0))=0 := by
    apply prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ t⟩)
    simp [oddGap,gap]
  rw [h,mul_zero]

theorem origin_val : (origin a).val=2^a := by rw [origin,ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [pow_succ]; have h:=Nat.two_pow_pos a;omega)]

theorem plus_odd (ha:0<a) :
    (((2^a:ℕ):ℤ)-1)*oddDen (origin a+1)=-(((2^a:ℕ):ℤ)+1)*oddDen (origin a) := by
  have L:1<2^a:=Nat.one_lt_two_pow_iff.mpr (by omega)
  have h:=odd_adjacent (origin a) (by rw [origin_val,pow_succ];omega)
  have e:((2^(a+1):ℕ):ℤ)=((2^a:ℕ):ℤ)*2:=by rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  rw [origin_val,e] at h
  linear_combination h

/-- The equation is over every valid odd-denominator recipient, even
when division by the dyadic part of the original derivative is impossible. -/
theorem plus_equation (φ:TruncatedProbeMenu.Base→+*R) (ha:0<a) :
    (((2^a:ℕ):R)-1)*probe R (origin a) (origin a+1) (origin a+1) 0=-(((2^a:ℕ):R)+1) := by
  have unit:IsUnit (oddDen (origin a):R):=by simpa using (base_odd _ (denominator_odd_part (origin a))).map φ
  have e:=congrArg (fun z:ℤ=>(z:R)) (plus_odd ha)
  push_cast at e
  rw [diagonal]
  push_cast
  linear_combination (Ring.inverse (oddDen (origin a):R))*e -
    ((2:R)^a+1)*(Ring.inverse_mul_cancel _ unit)

#print axioms adjacent
#print axioms plus_equation

end Paper7.MeshRatio
