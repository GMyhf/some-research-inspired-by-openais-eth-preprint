import Paper7.AlgebraNativeApproximation

/-! Integer coordinate polynomials are 1-Lipschitz on the 2-adic unit
polydisc. An integral test vanishing at a rational approximation yields a
literal divisibility relation in the ordinary integers. -/

namespace Paper7.NativeTopology

open MvPolynomial

variable {I : Type}

theorem integral_value (P : MvPolynomial I ℤ) (x : I→ℚ_[2]) (hx : ∀i,‖x i‖≤1) :
    ‖aeval x P‖≤1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using (Padic.norm_int_le_one (p:=2) a)
  | add P Q h h' => rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le h h')
  | mul_X P i h =>
    rw [map_mul,aeval_X,norm_mul]
    exact mul_le_one₀ h (norm_nonneg _) (hx i)

theorem integral_lipschitz (P : MvPolynomial I ℤ) {x y : I→ℚ_[2]} (hx : ∀i,‖x i‖≤1)
    (hy : ∀i,‖y i‖≤1) {e : ℝ} (he : 0≤e) (hxy : ∀i,‖x i-y i‖≤e) :
    ‖aeval x P-aeval y P‖≤e := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using he
  | add P Q h h' =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact (Padic.nonarchimedean _ _).trans (max_le h h')
  | mul_X P i h =>
    simp only [map_mul,aeval_X]
    rw [show aeval x P*x i-aeval y P*y i=(aeval x P-aeval y P)*x i+aeval y P*(x i-y i) by ring]
    apply (Padic.nonarchimedean _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans h
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (integral_value P y hy)).trans (hxy i)

/-- Intermediate circuit scalars are unrestricted. Only the final input to
the integral coordinate test has the stated rational congruence. -/
theorem evaluation_divisibility (A : MvPolynomial I ℤ) (z : I→ℤ) (y : I→ℚ) (p : ℕ)
    (close : ∀i,Congruent (y i) (z i:ℚ) p) (zero : aeval y A=0) : (2:ℤ)^p ∣ eval z A := by
  let x : I→ℚ_[2] := fun i => (y i:ℚ_[2])
  let t : I→ℚ_[2] := fun i => (z i:ℚ_[2])
  have ht (i : I) : ‖t i‖≤1 := Padic.norm_int_le_one _
  have hxy (i : I) : ‖x i-t i‖≤(1/2:ℝ)^p := by simpa [x,t] using norm_congruent (close i)
  have hx (i : I) : ‖x i‖≤1 := by
    rw [←sub_add_cancel (x i) (t i)]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hxy i).trans (pow_le_one₀ (by norm_num) (by norm_num))) (ht i))
  have h := integral_lipschitz A hx ht (by positivity) hxy
  have z0 : aeval x A=0 := by
    have h' := congrArg (algebraMap ℚ ℚ_[2]) zero
    rw [map_aeval,map_zero] at h'
    exact h'
  have tz : aeval t A=(eval z A:ℚ_[2]) := by
    change _=(algebraMap ℤ ℚ_[2]) (aeval z A)
    rw [map_aeval]; rfl
  rw [z0,tz,zero_sub,norm_neg] at h
  apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
  convert h using 1
  rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  norm_num

#print axioms integral_value
#print axioms integral_lipschitz
#print axioms evaluation_divisibility

end Paper7.NativeTopology
