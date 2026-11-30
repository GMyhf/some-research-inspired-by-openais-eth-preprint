import Paper7.MainLayoutSpectrum

/-! The actual auxiliary matrix admits the printed factorial denominator.
Integer matrix products implement the shifted falling factorials; agreement
with the swap matrix is verified on the entire explicit character basis. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

theorem alternator_expansion (lo k:ℕ) (z:ℚ) :
    (alternator lo k).eval z=(-1:ℚ)^lo*
      ∑j∈Finset.range (k+1), ((-2:ℚ)^j/j.factorial)*(descPochhammer ℚ j).eval (z-lo) := by
  simp only [alternator,eval_mul,eval_C,eval_sub,eval_comp,eval_X,eval_one]
  congr 1
  induction k with
  | zero => simp [MainExactParity.indicator,descPochhammer]; norm_num
  | succ k ih =>
    rw [MainExactParity.indicator,eval_add,eval_mul,eval_C,Finset.sum_range_succ,←ih]
    unfold MainExactParity.scalar
    ring

variable {T A:Type} [Fintype T] [DecidableEq T] [LinearOrder A] [Fintype A]

def increment (a:ℕ) (m:Label T A→Label T A→ℤ) (u y:Label T A) : ℤ :=
  (∑t,(m u y-m (exchange t u) y))-2*(a:ℤ)*m u y

def chain (lo:ℕ) : ℕ→Label T A→Label T A→ℤ
  | 0,u,y => if u=y then 1 else 0
  | j+1,u,y => increment (lo+j) (chain lo j) u y

def intMatrix (lo k:ℕ) (u y:Label T A) : ℤ :=
  (-1:ℤ)^lo*∑j∈Finset.range (k+1),(-1:ℤ)^j*(k.factorial/j.factorial:ℕ)*
    chain lo j (full u) y

noncomputable def act (m:Label T A→Label T A→ℤ) : (Label T A→ℚ)→ₗ[ℚ](Label T A→ℚ) where
  toFun x u := ∑y,(m u y:ℚ)*x y
  map_add' x z := by ext u; simp [mul_add,Finset.sum_add_distrib]
  map_smul' q x := by
    ext u
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun y _ => by ring)

omit [LinearOrder A] in
theorem increment_act (a:ℕ) (m:Label T A→Label T A→ℤ) (x:Label T A→ℚ) (u:Label T A) :
    act (increment a m) x u=2*weightOp (act m x) u-2*a*act m x u := by
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,increment,Int.cast_sub,Int.cast_sum,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,weight_apply]
  rw [Finset.sum_comm (f := fun y (_:T) => (m u y:ℚ)*x y),
      Finset.sum_comm (f := fun y t => (m (exchange t u) y:ℚ)*x y)]
  have scaled : (∑y,2*(a:ℚ)*(m u y:ℚ)*x y)=2*a*∑y,(m u y:ℚ)*x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [scaled]
  ring

theorem chain_character (lo j:ℕ) (b:Label T A) :
    act (chain lo j) (character b)=
      ((2:ℚ)^j*(descPochhammer ℚ j).eval ((negativeSites b).card-lo:ℚ)) • character b := by
  induction j with
  | zero =>
    funext u
    simp [chain,act,descPochhammer,ite_mul]
  | succ j ih =>
    funext u
    change act (increment (lo+j) (chain lo j)) (character b) u=_
    rw [increment_act,ih,map_smul,weight_character]
    simp only [Pi.smul_apply,smul_eq_mul,pow_succ,descPochhammer_succ_eval,Nat.cast_add]
    ring

omit [Fintype T] [DecidableEq T] [LinearOrder A] [Fintype A] in
theorem factorial_ratio (k j:ℕ) (h:j≤k) :
    ((k.factorial/j.factorial:ℕ):ℚ)*(j.factorial:ℚ)=k.factorial := by
  exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)

theorem int_character (lo k:ℕ) (b:Label T A) :
    act (intMatrix lo k) (character b)=(k.factorial:ℚ) • operator (alternator lo k) (character b) := by
  funext u
  change ∑y,(intMatrix lo k u y:ℚ)*(character b y:ℚ)=_
  simp only [intMatrix,Int.cast_mul,Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  have move (s:Finset ℕ) (c:ℕ→ℚ) (m:ℕ→Label T A→ℚ) :
      (∑y,((-1:ℚ)^lo*∑j∈s,c j*m j y)*character b y)=
      (-1:ℚ)^lo*∑j∈s,c j*(∑y,m j y*character b y) := by
    simp only [mul_assoc,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [move]
  have c (j:ℕ) : (∑ y,(chain lo j (full u) y:ℚ)*character b y)=
      (2:ℚ)^j*(descPochhammer ℚ j).eval ((negativeSites b).card-lo:ℚ)*
        ((-1:ℚ)^(negativeSites b).card*character b u) := by
    simpa only [Pi.smul_apply,smul_eq_mul,character_full] using congrFun (chain_character lo j b) (full u)
  rw [operator_character]
  simp only [c,Pi.smul_apply,smul_eq_mul,alternator_expansion]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have ratio := factorial_ratio k j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have nz : (j.factorial:ℚ)≠0 := by positivity
  rw [show (-2:ℚ)^j=(-1:ℚ)^j*2^j by rw [←mul_pow]; norm_num]
  field_simp
  rw [←ratio]
  ring

theorem cleared_matrix (lo k:ℕ) (u y:Label T A) :
    (intMatrix lo k u y:ℚ)=(k.factorial:ℚ)*matrix (alternator lo k) u y := by
  let x := unitColumn y
  have eq : act (intMatrix lo k) x=(k.factorial:ℚ) • operator (alternator lo k) x := by
    have expansion := basis_expansion x
    conv_lhs => rw [expansion,map_sum]
    conv_rhs => rw [expansion,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [map_smul,int_character,smul_smul]
    rw [mul_comm]
  have entry := congrFun eq u
  simpa [act,x,unitColumn,mul_ite,matrix] using entry

end Paper7.MainLayout

#print axioms Paper7.MainLayout.cleared_matrix
