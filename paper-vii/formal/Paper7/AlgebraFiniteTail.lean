import Paper7.AlgebraNativeApproximation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum

/-! The explicit finite geometric truncation at the legal real slots
x=y₀=0, y=2, i=0, odd node t=1, and probe ζ=1. The common multiplier
is evaluated from the entire printed mesh and its genuine derivative. -/

namespace Paper7.NativeTail

open Polynomial Finset
open scoped BigOperators

noncomputable def mesh (L : ℕ) : Polynomial ℚ :=
  ∏i∈range (2*L),(X-C ((i:ℚ)-L))

private theorem left_zero (L : ℕ) :
    (∏i∈range L,((L:ℚ)-i))=(L.factorial:ℚ) := by
  have h : L.descFactorial L=L.factorial := Nat.descFactorial_self L
  rw [←h,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  exact (Nat.cast_sub (le_of_lt (mem_range.mp hi))).symm

theorem mesh_derivative (k : ℕ) :
    (mesh (k+1)).derivative.eval 0=(-1:ℚ)^k*(k+1).factorial*k.factorial := by
  let L := k+1
  let A : Polynomial ℚ := ∏i∈range L,(X-C ((i:ℚ)-L))
  let B : Polynomial ℚ := ∏i∈range k,(X-C ((i:ℚ)+1))
  have fac : mesh L=A*(X*B) := by
    rw [mesh,show 2*L=L+L from by omega,prod_range_add]
    congr 1
    change (∏i∈range (k+1),(X-C (((L+i:ℕ):ℚ)-L)))=_
    rw [prod_range_succ']
    simp only [Nat.cast_add,add_sub_cancel_left,Nat.cast_zero,C_0,sub_zero,Nat.cast_succ]
    dsimp only [B]; ring
  have hA : A.eval 0=(L.factorial:ℚ) := by
    simpa [A,eval_prod,sub_eq_add_neg] using left_zero L
  have hB : B.eval 0=(-1:ℚ)^k*(k.factorial:ℚ) := by
    simp only [B,eval_prod,eval_sub,eval_X,eval_C,zero_sub,Finset.prod_neg,card_range]
    rw [←Finset.prod_range_add_one_eq_factorial,Nat.cast_prod]; congr 1
    apply prod_congr rfl; intro i _; push_cast; rfl
  change (mesh L).derivative.eval 0=_
  rw [fac,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_X,derivative_X,zero_mul,one_mul,mul_zero,zero_add,add_zero,hA,hB]
  dsimp only [L]; ring

theorem eval_mesh {L T : ℕ} (h : L≤T) : (mesh L).eval (T:ℚ)=((T+L).descFactorial (2*L):ℚ) := by
  rw [mesh,eval_prod,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  rw [eval_sub,eval_C,eval_X,Nat.cast_sub (by have := mem_range.mp hi; omega),Nat.cast_add]
  ring

/-- The common prefactor is an explicit nonzero integral multiple of
the full mesh modulus, uniformly at every natural probe above the mesh. -/
theorem prefactor {k T : ℕ} (hT : k+1≤T) :
    (mesh (k+1)).eval (T:ℚ) / (mesh (k+1)).derivative.eval 0 =
      ((2*(k+1):ℕ):ℚ)*((((-1:ℤ)^k)*((2*k+1).choose (k+1):ℤ)*((T+(k+1)).choose (2*(k+1)):ℤ):ℤ):ℚ) := by
  have hfac : (2*(k+1)).factorial=(2*(k+1))*((2*k+1).choose (k+1))*(k+1).factorial*k.factorial := by
    have hf := Nat.choose_mul_factorial_mul_factorial (show k+1≤2*k+1 by omega)
    rw [show 2*k+1-(k+1)=k from by omega] at hf
    conv_lhs => rw [show 2*(k+1)=(2*k+1)+1 from by omega,Nat.factorial_succ,←hf]
    ring
  have hsgn : (-1:ℚ)^k*(-1)^k=1 := by rw [←mul_pow]; norm_num
  rw [eval_mesh hT,mesh_derivative,Nat.descFactorial_eq_factorial_mul_choose,hfac]
  apply (div_eq_iff (by positivity : (-1:ℚ)^k*(k+1).factorial*k.factorial≠0)).mpr
  push_cast
  linear_combination -(2*((k:ℚ)+1))*((2*k+1).choose (k+1):ℚ)*
    ((T+(k+1)).choose (2*(k+1)):ℚ)*(k+1).factorial*k.factorial*hsgn

noncomputable def shortReciprocal (T : ℚ) (n : ℕ) := (1/T)*∑b∈range n,(2/T)^b

theorem reciprocal_tail {T : ℚ} (ht : T≠0) (hd : T-2≠0) (n : ℕ) :
    1/(T-2)-shortReciprocal T n=(2/T)^n/(T-2) := by
  have hh := geom_sum_mul_neg (2/T) n
  unfold shortReciprocal
  apply (eq_div_iff hd).mpr
  field_simp [ht,hd] at hh ⊢
  linear_combination -hh

/-- For every dyadic packet length L≥4 and every retained precision p≥2,
the exact and finite kernels at this tile differ in ℚ. Their difference
has an integral numerator multiple of 2^p with an odd denominator. -/
theorem crossing {a p : ℕ} (ha : 2≤a) (hp : 2≤p) :
    let L : ℕ := 2^a
    let T : ℕ := 2*L+1
    let f := (mesh L).eval (T:ℚ)/(mesh L).derivative.eval 0
    let exactKernel := f/((T:ℚ)-2)
    let finiteKernel := f*shortReciprocal T (p-1)
    exactKernel-finiteKernel=f*(2/(T:ℚ))^(p-1)/((T:ℚ)-2) ∧ exactKernel≠finiteKernel ∧
      ∃b d : ℤ,Odd d ∧ exactKernel-finiteKernel=(2:ℚ)^p*b/d := by
  dsimp only
  generalize hl : (2:ℕ)^a = L
  have h4 : 4≤L := hl ▸ (Nat.pow_le_pow_right (n:=2) (by decide) ha)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  rw [hk]
  let T : ℕ := 2*(k+1)+1
  let w : ℤ := (-1)^k*((2*k+1).choose (k+1):ℤ)*((T+(k+1)).choose (2*(k+1)):ℤ)
  let f := (mesh (k+1)).eval (T:ℚ)/(mesh (k+1)).derivative.eval 0
  have hw : w≠0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast
      (Nat.choose_pos (show k+1≤2*k+1 by omega)).ne')) (by exact_mod_cast
        (Nat.choose_pos (show 2*(k+1)≤T+(k+1) by dsimp [T]; omega)).ne')
  have hf : f=((2*(k+1):ℕ):ℚ)*(w:ℚ) := prefactor (by dsimp [T]; omega)
  have ht : (T:ℚ)≠0 := by dsimp [T]; positivity
  have hd : (T:ℚ)-2≠0 := by dsimp [T]; push_cast; linarith
  have eqn : f/((T:ℚ)-2)-f*shortReciprocal T (p-1)=f*(2/(T:ℚ))^(p-1)/((T:ℚ)-2) := by
    have he := congrArg (fun q : ℚ => f*q) (reciprocal_tail ht hd (p-1))
    dsimp only at he; linear_combination he
  change f/((T:ℚ)-2)-f*shortReciprocal T (p-1)=_ ∧ _ ∧ _
  refine ⟨eqn,?_,?_⟩
  · apply sub_ne_zero.mp
    rw [eqn,hf]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by exact_mod_cast hw))
      (pow_ne_zero _ (div_ne_zero (by decide) ht))) hd
  · let D : ℤ := (T:ℤ)^(p-1)*((T:ℤ)-2)
    have oddT : Odd (T:ℤ) := ⟨(k+1:ℕ),by dsimp [T]⟩
    have oddD : Odd ((T:ℤ)-2) := ⟨(k:ℤ),by dsimp [T]; ring⟩
    refine ⟨(k+1:ℕ)*w,D,oddT.pow.mul oddD,?_⟩
    rw [eqn,hf,show p=p-1+1 from by omega] 
    simp only [Nat.add_sub_cancel,pow_succ,div_pow,D,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]
    push_cast
    field_simp [ht,hd]

#print axioms mesh_derivative
#print axioms prefactor
#print axioms reciprocal_tail
#print axioms crossing

end Paper7.NativeTail
