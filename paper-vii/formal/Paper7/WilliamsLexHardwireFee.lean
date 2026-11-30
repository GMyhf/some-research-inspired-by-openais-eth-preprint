import Paper7.WilliamsAddressRates
import Paper7.WilliamsCertificateScaledFee

namespace Paper7.WilliamsLex
open WilliamsCertificate ReductionLanguages Filter
theorem hardwire_fee (K J:ℕ) (jp:0<J):∃ε:ℝ,0<ε ∧ ∀ᶠn:ℕ in atTop,
    ∀m:ℕ,m≤K*(n+1)→∀g:ℕ,(g:ℝ)≤2^(ε*m)→n+g≤2^(n/J):=by
  let L:=2*J;have lp:0<L:=by dsimp only [L];omega
  have lpos:(0:ℝ)<L:=by exact_mod_cast lp
  let ρ:ℝ:=1/(2*(L:ℝ))
  have rp:0<ρ:=by dsimp [ρ];positivity
  obtain ⟨ε,ep,scale⟩:=CircuitWilliams.addresses K ρ rp
  refine ⟨ε,ep,?_⟩
  filter_upwards [poly_floor (P:=id) PolyBound.identity lp,eventually_ge_atTop L] with n small large
  intro m fit g gate
  let q:=n/L
  have positive:1≤q:=Nat.div_pos large lp
  have rem_:n%L<L:=Nat.mod_lt _ lp;have total:=Nat.mod_add_div n L
  have double:n≤2*L*q:=by dsimp only [q] at positive ⊢;nlinarith [Nat.mul_le_mul_left L positive]
  have rat:(n:ℝ)≤2*(L:ℝ)*(q:ℝ):=by exact_mod_cast double
  have ex:ρ*n≤(q:ℝ):=by dsimp only [ρ];rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)];nlinarith
  have narrow:=gate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((scale n (lp.trans_le large) m fit).trans ex))
  rw [Real.rpow_natCast] at narrow
  have count:g≤2^q:=by exact_mod_cast narrow
  have split_:q=(n/J)/2:=by rw [Nat.div_div_eq_div_mul,Nat.mul_comm J 2]
  have fewer:q+1≤n/J:=by have h:=Nat.div_mul_le_self (n/J) 2;rw [←split_] at h;omega
  have ns:n≤2^q:=small
  calc n+g≤2^q+2^q:=Nat.add_le_add ns count
       _=2^(q+1):=by rw [pow_succ];omega
       _≤_:=Nat.pow_le_pow_right Nat.zero_lt_two fewer
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.hardwire_fee
