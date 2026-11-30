import Paper7.AlgebraPermissionExponentialTail
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt

/-! The growing-menu square-log hypothesis implies a strict simultaneous
tail bound, including the retained-block count. The integer margin is
taken separately at each physical layout width. -/
namespace Paper7.PermissionMenuSchedule

open Finset Filter Real Asymptotics
open scoped Topology BigOperators

def denominator (L w:ℕ) : ℕ := 1000000000*L*(w.sqrt+1)
noncomputable def radius (N L w:ℕ) : ℝ := (N:ℝ)/denominator L w
def margin (N L w:ℕ) : ℕ := N/denominator L w
noncomputable def load (L q:ℕ) : ℝ := (L:ℝ)^2*q*log (2+(L:ℝ)*q)
def ready (N L q:ℕ) : Prop := 1000000000000000000000*load L q≤N

theorem eventually_ready (L q:ℕ→ℕ)
    (h:(fun n:ℕ=>load (L n) (q n)) =o[atTop] (fun n:ℕ=>(n:ℝ))) :
    ∀ᶠ n:ℕ in atTop,ready n (L n) (q n) := by
  filter_upwards [h.bound (show (0:ℝ)<1/1000000000000000000000 by norm_num)] with n a
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at a
  have b := (le_abs_self (load (L n) (q n))).trans a
  unfold ready
  linarith only [b]

theorem den_pos {L:ℕ} (pos:0<L) (w:ℕ) : 0<denominator L w := by unfold denominator;positivity

theorem den_mono (L:ℕ) {w q:ℕ} (h:w≤q) : denominator L w≤denominator L q := by
  unfold denominator
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt h))

theorem radius_mono (N:ℕ) {L w q:ℕ} (lp:0<L) (h:w≤q) : radius N L q≤radius N L w :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast den_pos lp w) (by exact_mod_cast den_mono L h)

theorem room {N L q:ℕ} (lp:0<L) (qp:0<q) (funds:ready N L q) :
    2≤radius N L q ∧ 2*((L:ℝ)*q+1)*exp (-(radius N L q)^2/(40*N))<1 := by
  let D : ℝ := denominator L q
  let S := 2+(L:ℝ)*q
  have dp : 0<D := by dsimp only [D];exact_mod_cast den_pos lp q
  have d1 : 1≤D := by dsimp only [D];exact_mod_cast den_pos lp q
  have two : 2≤S := le_add_of_nonneg_right (by positivity)
  have sp : 0<S := by linarith
  have lpos : 1/2≤log S := by
    have z := one_sub_inv_le_log_of_pos sp
    have inv : S⁻¹≤(2:ℝ)⁻¹ := inv_anti₀ (by norm_num) two
    linarith
  have upper : D^2≤4000000000000000000*(L:ℝ)^2*q := by
    have a:(q.sqrt:ℝ)^2≤q := by exact_mod_cast Nat.sqrt_le' q
    have b:(1:ℝ)≤q.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr qp
    have c : ((q.sqrt:ℝ)+1)^2≤4*(q:ℝ) := by nlinarith only [a,b,mul_self_nonneg ((q.sqrt:ℝ)-1)]
    dsimp [D,denominator]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left c (sq_nonneg (L:ℝ))]
  have money : 80*D^2*log S ≤ N := by
    have h := mul_le_mul_of_nonneg_right upper (show 0≤log S by linarith)
    change 1000000000000000000000*((L:ℝ)^2*q*log S)≤N at funds
    have l : 0≤(L:ℝ)^2*q*log S := mul_nonneg (by positivity) (by linarith)
    linarith only [h,funds,l]
  have d2 : 2*D≤(N:ℝ) := by
    have a := mul_le_mul_of_nonneg_left lpos (sq_nonneg D)
    nlinarith only [money,a,d1,sq_nonneg (D-1)]
  have np : 0<(N:ℝ) := by linarith
  change 2≤(N:ℝ)/D ∧ _
  refine ⟨(le_div_iff₀ dp).mpr d2,?_⟩
  have rel : -(radius N L q)^2/(40*N)≤-(2*log S) := by
    change -((N:ℝ)/D)^2/(40*N)≤_
    field_simp [dp.ne',np.ne']
    nlinarith only [money]
  have expo := exp_le_exp.mpr rel
  rw [exp_neg,show 2*log S=log S+log S by ring,exp_add,exp_log sp] at expo
  have prod := mul_le_mul_of_nonneg_left expo (show 0≤2*((L:ℝ)*q+1) by positivity)
  apply prod.trans_lt
  rw [←div_eq_mul_inv]
  apply (div_lt_one (mul_pos sp sp)).mpr
  change _ < S*S
  have id : (L:ℝ)*q+1=S-1 := by dsimp [S];ring
  rw [id]
  nlinarith only [sq_nonneg (S-1)]

theorem integer_margin {N L w q:ℕ} (lp:0<L) (wp:0<w) (wq:w≤q) (enough:2≤radius N L q) :
    (margin N L w:ℝ)≤radius N L w ∧ N≤4000000000*L*margin N L w*w.sqrt := by
  have dp := den_pos lp w
  have dp' : (0:ℝ)<denominator L w := by exact_mod_cast dp
  have size := enough.trans (radius_mono N lp wq)
  have h : 2*denominator L w≤N := by exact_mod_cast (le_div_iff₀ dp').mp size
  have one : 1≤N/denominator L w := (Nat.le_div_iff_mul_le dp).mpr (by omega)
  constructor
  · apply (le_div_iff₀ dp').mpr
    exact_mod_cast Nat.div_mul_le_self N (denominator L w)
  · have r := Nat.mod_lt N dp
    have recov := Nat.mod_add_div N (denominator L w)
    have ed := Nat.mul_le_mul_left (denominator L w) one
    have dd : N≤2*denominator L w*margin N L w := by
      dsimp [margin];nlinarith only [r,recov,ed]
    have s : w.sqrt+1≤2*w.sqrt := by have:=Nat.sqrt_pos.mpr wp;omega
    calc
      _ ≤ 2*denominator L w*margin N L w := dd
      _ ≤ 2*(1000000000*L*(2*w.sqrt))*margin N L w := by unfold denominator;gcongr
      _ = _ := by ring

#print axioms eventually_ready
#print axioms room
#print axioms integer_margin
end Paper7.PermissionMenuSchedule
