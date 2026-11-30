import Paper7.AlgebraPermissionGatePrice
import Mathlib.Analysis.SpecificLimits.Normed

/-! The printed rational tradeoff and its unconditional exponential
finite bounds for the support and the forbidden monomial count. -/
namespace Paper7.PermissionGateGrowth
open Finset Filter PermissionGateContexts PermissionGatePrice
open scoped Classical
noncomputable section
variable {N:ℕ}(large:4≤N)
include large
theorem band_nonempty:(band N).Nonempty:=by
  refine ⟨N/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩⟩
theorem cap_pos:0<cap N:=by
  obtain ⟨q,hq⟩:=band_nonempty large
  exact (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).trans_le (le_sup (f:=factor N) hq)
def lower (N:ℕ):ℚ:=((N-1).factorial:ℚ)/cap N
theorem fiber_ratio {q:ℕ}(hq:q∈band N):
    2^(N/3-1)*factor N q≤(N-1).factorial:=by
  obtain ⟨_,lo,hi⟩:=mem_filter.mp hq
  let a:=q-1;let b:=N-q-1
  have add:a+b=N-2:=by dsimp [a,b];omega
  have kmin:N/3-1≤min a b:=by dsimp [a,b];omega
  have step:2^(N/3-1)≤(a+b).choose a:=(Nat.pow_le_pow_right (by decide) kmin).trans (PositiveRectangles.choose_lower a b)
  have ratio:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at ratio
  have joined: 2^(N/3-1)*(a.factorial*b.factorial)≤(a+b).factorial:=by
    rw [←ratio,mul_assoc]
    exact Nat.mul_le_mul_right _ step
  exact joined.trans (Nat.factorial_le (by omega))

theorem exponential: (2:ℕ)^(N/3-1)*cap N≤(N-1).factorial:=by
  obtain ⟨q,hq,eq⟩:=Finset.sup_mem_of_nonempty (f:=factor N) (band_nonempty large)
  change factor N q=cap N at eq;rw [←eq];exact fiber_ratio large hq

theorem rational {S C:ℕ}(price:middle N*(N-1).factorial≤S*((middle N+C)*cap N)):
    lower N≤(S:ℚ)*(1+(C:ℚ)/middle N) ∧ ((2:ℕ)^(N/3-1):ℚ)≤lower N:=by
  have hp:(0:ℚ)<cap N:=by exact_mod_cast cap_pos large
  have ep:(0:ℚ)<middle N:=by exact_mod_cast Nat.factorial_pos ((N+1)/2-1)
  have p: (middle N:ℚ)*(N-1).factorial≤(S:ℚ)*((middle N+C:ℕ)*cap N):=by exact_mod_cast price
  have e: ((2:ℕ)^(N/3-1):ℚ)*cap N≤(N-1).factorial:=by exact_mod_cast exponential large
  constructor
  · unfold lower
    apply (div_le_iff₀ hp).mpr
    field_simp [ep.ne']
    push_cast at p
    nlinarith only [p]
  · exact (le_div_iff₀ hp).mpr e

theorem many {S C:ℕ}(price:middle N*(N-1).factorial≤S*((middle N+C)*cap N))(cheap:2*S≤2^(N/3-1)):
    (N/8)^(N/8)≤middle N ∧ middle N≤C:=by
  have q:=rational large price
  have ep:(0:ℚ)<middle N:=by exact_mod_cast Nat.factorial_pos ((N+1)/2-1)
  constructor
  · let k:=N/8
    have h:=Nat.factorial_mul_pow_sub_le_factorial (n:=k) (m:=k+k) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    have mono:k^k≤k.factorial*k^k:=Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    exact mono.trans (h.trans (Nat.factorial_le (by dsimp [k,middle];omega)))
  · have s:0<S:=by
      by_contra! zero
      have o:0<middle N*(N-1).factorial:=Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact (Nat.not_le_of_gt o) (by simpa only [Nat.eq_zero_of_le_zero zero,zero_mul] using price)
    have capped: (2:ℚ)*S≤((2:ℕ)^(N/3-1):ℚ):=by exact_mod_cast cheap
    have z:=capped.trans (q.2.trans q.1)
    have lower_: (2:ℚ)≤1+C/middle N:=by
      by_contra! no
      have strict:=mul_lt_mul_of_pos_left no (by exact_mod_cast s:0<(S:ℚ))
      linarith only [strict,z]
    have one:(1:ℚ)≤C/middle N:=by linarith only [lower_]
    have result: (middle N:ℚ)≤C:=by simpa only [one_mul] using (le_div_iff₀ ep).mp one
    exact_mod_cast result

#print axioms exponential
#print axioms rational
#print axioms many
end
end Paper7.PermissionGateGrowth
