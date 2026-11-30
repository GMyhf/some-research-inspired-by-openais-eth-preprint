import Paper7.FeatureInterfaceLog
import Paper7.PolynomialBounds

namespace Paper7.FeatureInterface

open PolynomialBounds

theorem exponential_width {N T w c : ℕ}
    (width : (w : ℝ) ≤ c*Real.logb 2 ((N+T+2 : ℕ) : ℝ)) :
    2^w ≤ (N+T+2)^c := by
  have h : (2 : ℝ)^w ≤ ((N+T+2 : ℕ) : ℝ)^c := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one]
    exact width
  exact_mod_cast h

theorem bounded_cost {s r d w M H c : ℕ} (hs : s ≤ M) (hr : r ≤ M) (hd : d ≤ M)
    (hw : 2^w ≤ H^c) : bound s r d w ≤ 16*(M+1)^5*H^c := by
  calc
    _ ≤ 16*(M+1)*(M+1)*(M+1)^3*H^c :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 16 (Nat.succ_le_succ hs)) (Nat.succ_le_succ hr))
        (Nat.pow_le_pow_left (Nat.succ_le_succ hd) 3)) hw
    _ = _ := by ring

def envelope (A e c : ℕ) (T k : ℕ → ℕ) (N : ℕ) :=
  16*(A*(N+T N+1)^e+1)^5*(N+T N+2)^c+k N

theorem envelope_polynomial (A e c : ℕ) {T k : ℕ → ℕ}
    (time : Bounded T) (substitution : Bounded k) : Bounded (envelope A e c T k) := by
  have ht : Bounded (fun N => N+T N) := add identity time
  have h1 := add ht (const 1)
  have h2 := add ht (const 2)
  have size := mul (const A) (power h1 e)
  exact add (mul (mul (const 16) (power (add size (const 1)) 5)) (power h2 c)) substitution

/-- This is the usual superpolynomial lower bound, with constants and
finite initial exceptions stated explicitly. -/
def Superpolynomial (B : ℕ → ℝ) : Prop :=
  ∀ A e : ℕ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (A*(N+1)^e : ℕ) < B N

theorem not_polynomial_majorant {B : ℕ → ℝ} (hard : Superpolynomial B)
    {F : ℕ → ℕ} (poly : Bounded F) (N₀ : ℕ)
    (majorant : ∀ N, N₀ ≤ N → B N ≤ F N) : False := by
  obtain ⟨A,e,hF⟩ := poly
  obtain ⟨N₁,hB⟩ := hard A e
  have lo := hB (max N₀ N₁) (le_max_right _ _)
  have cast : (F (max N₀ N₁) : ℝ) ≤ ((A*(max N₀ N₁+1)^e : ℕ) : ℝ) := by
    exact_mod_cast hF (max N₀ N₁)
  have hi := (majorant (max N₀ N₁) (le_max_left _ _)).trans cast
  exact (not_lt_of_ge hi) lo

end Paper7.FeatureInterface

#print axioms Paper7.FeatureInterface.exponential_width
#print axioms Paper7.FeatureInterface.not_polynomial_majorant
