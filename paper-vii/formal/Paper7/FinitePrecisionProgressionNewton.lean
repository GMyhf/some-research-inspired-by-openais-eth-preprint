import Paper7.FinitePrecisionCreationTerminal

/-! Integral polynomials on an arithmetic progression have diagonal
Newton weights d^n n!, measured in the original atomic input variable. -/

namespace Paper7.ProgressionNewton

open FinitePrecision MvPolynomial Finset
open scoped Classical BigOperators

inductive Span (r d : ℤ) : (ℕ→ℤ)→Prop
  | basis (k : ℕ) : Span r d (fun x=>d^k*(x.descFactorial k : ℤ))
  | add {f g} : Span r d f → Span r d g → Span r d (fun x=>f x+g x)
  | scale (a : ℤ) {f} : Span r d f → Span r d (fun x=>a*f x)

theorem Span.mulInput {r d : ℤ} {f : ℕ→ℤ} (hf : Span r d f) :
    Span r d (fun x=>f x*(r+d*x)) := by
  induction hf with
  | basis k=>
    convert (Span.basis (r:=r) (d:=d) (k+1)).add ((Span.basis k).scale (r+d*k)) using 1
    funext x
    rw [←descPochhammer_eval_eq_descFactorial ℤ x (k+1),descPochhammer_succ_eval,
      descPochhammer_eval_eq_descFactorial,pow_succ]
    ring
  | add _ _ ih jh=>simpa only [add_mul] using ih.add jh
  | scale a _ ih=>simpa only [mul_assoc] using ih.scale a

theorem polynomial_span (r d : ℤ) (P : MvPolynomial Unit ℤ) :
    Span r d (fun x=>eval (fun _=>r+d*x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a=>simpa using (Span.basis (r:=r) (d:=d) 0).scale a
  | add P Q ih jh=>simpa only [map_add] using ih.add jh
  | mul_X P i ih=>simpa only [map_mul,eval_X] using ih.mulInput

theorem difference_dvd {r d : ℤ} {f : ℕ→ℤ} (hf : Span r d f) (n : ℕ) :
    d^n*(n.factorial:ℤ)∣(fwdDiff (1:ℕ))^[n] f 0 := by
  induction hf with
  | basis k=>
    simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,←mul_assoc]
    change d^n*(n.factorial:ℤ)∣(fwdDiff (1:ℕ))^[n]
      ((d^k*(k.factorial:ℤ)) • (fun x : ℕ=>(x.choose k:ℤ))) 0
    rw [fwdDiff_iter_const_smul,Pi.smul_apply,zsmul_eq_mul,fwdDiff_iter_choose_zero]
    split_ifs with same
    · subst k;simp
    · simp
  | add _ _ ih jh=>
    simpa only [←Pi.add_def,fwdDiff_iter_add,Pi.add_apply] using dvd_add ih jh
  | scale a _ ih=>
    change d^n*(n.factorial:ℤ)∣(fwdDiff (1:ℕ))^[n] (a • _) 0
    rw [fwdDiff_iter_const_smul,Pi.smul_apply,zsmul_eq_mul]
    exact dvd_mul_of_dvd_right ih a

theorem polynomial_difference (r d : ℤ) (N : ℕ) (P : MvPolynomial Unit ℤ) (i : UnaryBox N) :
    d^(i ()).val*((i ()).val.factorial:ℤ)∣
      mixedDifference (fun x=>eval (fun _=>r+d*(x ()).val) P) i := by
  rw [unary_difference N (fun x : ℕ=>eval (fun _=>r+d*x) P) i]
  exact difference_dvd (polynomial_span r d P) _

noncomputable def falling (r d : ℤ) (n : ℕ) : MvPolynomial Unit ℤ :=
  ∏j∈range n,(X ()-C (r+d*j))

theorem eval_falling (r d : ℤ) (n x : ℕ) :
    eval (fun _=>r+d*x) (falling r d n)=d^n*(x.descFactorial n:ℤ) := by
  induction n with
  | zero=>simp [falling]
  | succ n ih=>
    rw [falling,prod_range_succ,map_mul]
    change eval (fun _=>r+d*x) (falling r d n)*eval (fun _=>r+d*x) (X ()-C (r+d*n))=_
    rw [ih,map_sub,eval_X,eval_C,←descPochhammer_eval_eq_descFactorial ℤ x (n+1),
      descPochhammer_succ_eval,descPochhammer_eval_eq_descFactorial,pow_succ]
    ring

def Represented (r d : ℤ) (N w : ℕ) (f : UnaryBox N→ℤ) : Prop :=
  ∃P : MvPolynomial Unit ℤ,∀x : UnaryBox N,
    eval (fun _=>r+d*(x ()).val) P≡f x [ZMOD (2:ℤ)^w]

theorem sum_modEq {J : Type} (s : Finset J) {m : ℤ} {f g : J→ℤ}
    (h : ∀i∈s,f i≡g i [ZMOD m]) : (∑i∈s,f i)≡(∑i∈s,g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj=>h j (by simp [hj])))

theorem criterion (r d : ℤ) (N w : ℕ) (f : UnaryBox N→ℤ) :
    Represented r d N w f ↔ ∀i : UnaryBox N,∃b : ℤ,
      (d^(i ()).val*((i ()).val.factorial:ℤ))*b≡mixedDifference f i [ZMOD (2:ℤ)^w] := by
  constructor
  · rintro ⟨P,hP⟩ i
    obtain ⟨b,hb⟩:=polynomial_difference r d N P i
    exact ⟨b,hb ▸ mixedDifference_modEq hP i⟩
  · intro h
    choose b hb using h
    refine ⟨∑i : UnaryBox N,C (b i)*falling r d (i ()).val,fun x=>?_⟩
    simp only [map_sum,map_mul,eval_C,eval_falling,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have sum := sum_modEq univ (fun i _=>(hb i).mul_left (binomial (x ()) (i ())))
    have rearrange (i : UnaryBox N) :
        b i*(d^(i ()).val*(((i ()).val.factorial:ℤ)*((x ()).val.choose (i ()).val:ℤ)))=
        binomial (x ()) (i ())*((d^(i ()).val*((i ()).val.factorial:ℤ))*b i) := by
      unfold binomial;ring
    simp_rw [rearrange]
    apply sum.trans
    have reconstruct : (∑i : UnaryBox N,binomial (x ()) (i ())*mixedDifference f i)=f x := by
      simpa only [Fintype.prod_unique] using mixed_reconstruction f x
    rw [reconstruct]

#print axioms polynomial_difference
#print axioms eval_falling
#print axioms criterion

end Paper7.ProgressionNewton
