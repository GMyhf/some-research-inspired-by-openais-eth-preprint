import Paper7.FinitePrecisionShiftPrice
import Paper7.AlgebraCanonicalLift

/-! Exact terminal-price tools for the actual P5 creation table.
An integral polynomial baseline is free in this algebraic model, while
the final shift still obeys the complete finite-box Newton criterion. -/

namespace Paper7.CreationPrice

open FinitePrecision MvPolynomial
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {side : I→ℕ}

omit [Fintype I] [DecidableEq I] in
theorem terminal_translate (p a : ℕ) (f : Box side→ℤ) (P : MvPolynomial I ℤ) :
    Terminal p a (fun x=>f x+eval (fun i=>((x i).val : ℤ)) P) ↔ Terminal p a f := by
  rw [terminal_iff_numerator,terminal_iff_numerator]
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨Q-C ((2:ℤ)^a)*P,fun x=>?_⟩
    have h := (hQ x).sub (Int.ModEq.refl ((2:ℤ)^a*eval (fun i=>((x i).val : ℤ)) P))
    simpa only [map_sub,map_mul,eval_C,Int.add_mul,Int.mul_add,add_sub_cancel_right] using h
  · rintro ⟨Q,hQ⟩
    refine ⟨Q+C ((2:ℤ)^a)*P,fun x=>?_⟩
    simpa only [map_add,map_mul,eval_C,Int.mul_add] using
      (hQ x).add (Int.ModEq.refl ((2:ℤ)^a*eval (fun i=>((x i).val : ℤ)) P))

theorem price_translate (p : ℕ) (f : Box side→ℤ) (P : MvPolynomial I ℤ) :
    terminalPrice p (fun x=>f x+eval (fun i=>((x i).val : ℤ)) P)=terminalPrice p f := by
  apply Nat.le_antisymm
  · apply (terminal_iff_price_le _ _ _).mp
    exact (terminal_translate p _ f P).mpr ((least_terminal_exponent p f).1)
  · apply (terminal_iff_price_le _ _ _).mp
    exact (terminal_translate p _ f P).mp ((least_terminal_exponent p _).1)

omit [Fintype I] [DecidableEq I] in
theorem terminal_neg (p a : ℕ) (f : Box side→ℤ) :
    Terminal p a (fun x=>-f x) ↔ Terminal p a f := by
  rw [terminal_iff_numerator,terminal_iff_numerator]
  constructor <;> rintro ⟨P,hP⟩ <;> refine ⟨-P,fun x=>?_⟩ <;>
    simpa only [map_neg,mul_neg,neg_neg] using (hP x).neg

theorem price_neg (p : ℕ) (f : Box side→ℤ) :
    terminalPrice p (fun x=>-f x)=terminalPrice p f := by
  apply Nat.le_antisymm
  · exact (terminal_iff_price_le _ _ _).mp ((terminal_neg p _ f).mpr (least_terminal_exponent p f).1)
  · exact (terminal_iff_price_le _ _ _).mp ((terminal_neg p _ f).mp (least_terminal_exponent p _).1)

theorem scaled_price_le (N p : ℕ) (f : UnaryBox N→ℤ) :
    terminalPrice (p+1) (fun x=>(2:ℤ)^p*f x)≤factOrder (N-1)-p := by
  rw [terminalPrice,Finset.sup_le_iff]
  intro i _
  split
  next=>omega
  next nonzero=>
    have divides : 2^p∣coefficientResidue (p+1) (fun x=>(2:ℤ)^p*f x) i := by
      apply (shiftResidue_dvd (by omega : p≤p+1) _).mpr
      rw [mixedDifference_scale]
      exact dvd_mul_right _ _
    have order := (Nat.prime_two.pow_dvd_iff_le_factorization nonzero).mp divides
    have hi : (i ()).val<N := (i ()).isLt
    have upper : factOrder (i ()).val≤factOrder (N-1) := factOrder_mono (by omega)
    simp only [factorialWeight,Fintype.prod_unique]
    change factOrder (i ()).val-_≤_
    omega

theorem scaled_binomial_price (p : ℕ) (m : Box side) :
    terminalPrice (p+1) (fun x : Box side=>(2:ℤ)^p*∏i,binomial (x i) (m i))=
      (factorialWeight m).factorization 2-p := by
  have coefficient (k : Box side) :
      coefficientResidue (p+1) (fun x=>(2:ℤ)^p*∏i,binomial (x i) (m i)) k=
        if k=m then 2^p else 0 := by
    rw [coefficientResidue,mixedDifference_scale,mixedDifference_binomial]
    by_cases same : k=m
    · simp only [same,if_true,mul_one]
      have smaller : (2:ℤ)^p<2^(p+1) := by
        have positive : (0:ℤ)<2^p := by positivity
        rw [pow_succ]
        omega
      rw [Int.emod_eq_of_lt (by positivity) smaller]
      norm_cast
    · simp [same]
  rw [terminalPrice]
  apply Nat.le_antisymm
  · rw [Finset.sup_le_iff]
    intro k _
    by_cases same : k=m
    · subst k
      rw [coefficient,if_pos rfl,if_neg (by positivity : (2:ℕ)^p≠0),Nat.factorization_pow_self Nat.prime_two]
    · simp [coefficient,same]
  · apply le_trans _ (Finset.le_sup (s:=Finset.univ) (b:=m) (by simp))
    rw [coefficient,if_pos rfl,if_neg (by positivity : (2:ℕ)^p≠0),Nat.factorization_pow_self Nat.prime_two]

#print axioms terminal_translate
#print axioms price_translate
#print axioms scaled_price_le
#print axioms scaled_binomial_price

end Paper7.CreationPrice
