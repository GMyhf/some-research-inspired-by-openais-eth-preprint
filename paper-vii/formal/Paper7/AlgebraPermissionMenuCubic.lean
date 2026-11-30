import Paper7.AlgebraPermissionMenuChebyshev
import Paper7.AlgebraPermissionMenuRetained

/-! Explicit cubic-menu schedule from Chebyshev and the direct finite
second-moment calculation. -/
namespace Paper7.PermissionMenuCubic
open Finset Filter Asymptotics Real PermissionMenuSchedule
open scoped Topology BigOperators

def cubeLoad (L q:ℕ):ℝ:=(L:ℝ)^3*q^2

theorem den_square {L w:ℕ}(wp:0<w):
    (denominator L w:ℝ)^2≤4000000000000000000*(L:ℝ)^2*w:=by
  have a:(w.sqrt:ℝ)^2≤w:=by exact_mod_cast Nat.sqrt_le' w
  have b:(1:ℝ)≤w.sqrt:=by exact_mod_cast Nat.sqrt_pos.mpr wp
  have d:((w.sqrt:ℝ)+1)^2≤4*w:=by nlinarith only [a,b,sq_nonneg ((w.sqrt:ℝ)-1)]
  unfold denominator;push_cast
  nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (L:ℝ))]

theorem per {N k L w:ℕ}(pos:0<N)(lp:0<L)(wp:0<w)(fit:6*k≤N):
    68*(k:ℝ)/(radius N L w)^2≤272000000000000000000*(L:ℝ)^2*w/N:=by
  have np:0<(N:ℝ):=by exact_mod_cast pos
  have dp:0<(denominator L w:ℝ):=by exact_mod_cast den_pos lp w
  have kn:(k:ℝ)≤N:=by exact_mod_cast (show k≤N by omega)
  have upper:=den_square (L:=L) wp
  have h:68*(k:ℝ)*(denominator L w:ℝ)^2≤(N:ℝ)*(272000000000000000000*(L:ℝ)^2*w):=by
    have cut:=mul_le_mul kn upper (sq_nonneg (denominator L w:ℝ)) np.le
    nlinarith only [cut]
  unfold radius
  field_simp [np.ne',dp.ne']
  nlinarith only [h]

theorem ready_of_cubic {N L q:ℕ}(lp:0<L)(qp:0<q)(funds:10^25*cubeLoad L q≤N):ready N L q:=by
  have a:(1:ℝ)≤L:=by exact_mod_cast lp
  have b:(1:ℝ)≤q:=by exact_mod_cast qp
  have m:(1:ℝ)≤(L:ℝ)*q:=by nlinarith only [mul_le_mul a b zero_le_one (Nat.cast_nonneg _)]
  have w:log (2+(L:ℝ)*q)≤3*((L:ℝ)*q):=by
    have h:=log_le_sub_one_of_pos (show (0:ℝ)<2+(L:ℝ)*q by positivity);linarith
  have step:=mul_le_mul_of_nonneg_left w (show 0≤(L:ℝ)^2*q by positivity)
  have cw:0≤cubeLoad L q:=by unfold cubeLoad;positivity
  unfold cubeLoad at *;unfold ready load
  nlinarith only [funds,step,cw]

theorem union {N k L q:ℕ}{Q:Type}[Fintype Q](pos:0<N)(lp:0<L)(qp:0<q)(fit:6*k≤N)
    (count:Fintype.card Q≤L*q+1)(funds:10^25*cubeLoad L q≤N):
    (∑_i:Q,68*(k:ℝ)/(radius N L q)^2)<1:=by
  have np:0<(N:ℝ):=by exact_mod_cast pos
  have mass:(Fintype.card Q:ℝ)≤2*((L:ℝ)*q):=by exact_mod_cast (show Fintype.card Q≤2*(L*q) by have positive:=Nat.mul_pos lp qp;omega)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul mass (per pos lp qp fit) (by positivity) (by positivity)).trans_lt ?_
  rw [←mul_div_assoc];apply (div_lt_one np).mpr
  have positive:0<cubeLoad L q:=by unfold cubeLoad;positivity
  unfold cubeLoad at *
  nlinarith only [funds,positive]

theorem eventually_cubic (L q:ℕ→ℕ)
    (less:(fun n:ℕ=>cubeLoad (L n) (q n))=o[atTop](fun n:ℕ=>(n:ℝ))):
    ∀ᶠ n:ℕ in atTop,10^25*cubeLoad (L n) (q n)≤n:=by
  filter_upwards [less.bound (show (0:ℝ)<1/10^25 by norm_num)] with n h
  have pos:0≤cubeLoad (L n) (q n):=by unfold cubeLoad;positivity
  rw [Real.norm_of_nonneg pos,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  linarith

#print axioms per
#print axioms union
#print axioms eventually_cubic
end Paper7.PermissionMenuCubic
