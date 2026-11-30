import Paper7.OrdinaryMenuPermissionShape
import Paper7.GlobalParityPrintedPadding
import Mathlib.Algebra.Order.Ring.Pow

/-! The original ceiling of the squared real logarithm is known throughout the last eighty integer orders below each sufficiently large power of two. -/
namespace Paper7.OrdinaryMenuDiagonal.RegularOrder

private theorem large_power (k:ℕ) (hk:16≤k):320*k<2^k:=by
  induction k,hk using Nat.le_induction with
  | base=>decide
  | succ n hn ih=>rw [pow_succ];omega

theorem actual_copies (N k:ℕ) (hk:16≤k) (below:N+2≤2^k) (close:2^k<N+2+80):
    PhysicalCells.printedK N=k^2:=by
  let x:ℝ:=((N+2:ℕ):ℝ)
  let b:ℝ:=(2:ℝ)^k
  have xb:x≤b:=by dsimp only [x,b];exact_mod_cast below
  have d:b<x+80:=by dsimp only [x,b];exact_mod_cast close
  have dx:0<x:=by dsimp [x];positivity
  have db:0<b:=by dsimp [b];positivity
  have K:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have wide:320*(k:ℝ)<b:=by dsimp only [b];exact_mod_cast large_power k hk
  have nonneg:0≤x/b:=div_nonneg dx.le db.le
  have bernoulli:=one_add_mul_sub_le_pow (a:=x/b) (by linarith:-1≤x/b) (2*k)
  have oneHalf:1/2 < 1+((2*k:ℕ):ℝ)*(x/b-1):=by
    push_cast
    apply (mul_lt_mul_iff_of_pos_right db).mp
    have h:=mul_lt_mul_of_pos_left (show (-80:ℝ)<x-b by linarith) (show 0<2*(k:ℝ) by positivity)
    calc
      (1/2:ℝ)*b=b/2:=by ring
      _ < b+2*(k:ℝ)*(x-b):=by linarith
      _ = (1+2*(k:ℝ)*(x/b-1))*b:=by field_simp
  have frac:(1/2:ℝ)<(x/b)^(2*k):=oneHalf.trans_le bernoulli
  have log:=Real.logb_lt_logb (b:=2) (by norm_num) (by norm_num) frac
  have logb:Real.logb 2 b=k:=by dsimp [b];rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  have logDiv:Real.logb 2 (1/2) = -1:=by rw [Real.logb_div (by norm_num) (by norm_num),Real.logb_one,Real.logb_self_eq_one (by norm_num)];norm_num
  rw [logDiv,Real.logb_pow,Real.logb_div dx.ne' db.ne',logb] at log
  push_cast at log
  let z:=Real.logb 2 x
  have zn:0≤z:=Real.logb_nonneg (by norm_num) (by dsimp [x];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N])
  have zk:z≤(k:ℝ):=(Real.logb_le_logb_of_le (by norm_num) dx xb).trans logb.le
  have low:(k:ℝ)^2-1<z^2:=by change -1<2*(k:ℝ)*(z-k) at log;nlinarith [sq_nonneg (z-k)]
  change ⌈z^2⌉₊=k^2
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    simpa only [Nat.cast_pow] using (sq_le_sq₀ zn K.le).mpr zk
  · by_contra! h
    have e:⌈z^2⌉₊+1≤k^2:=h
    have r:((⌈z^2⌉₊:ℕ):ℝ)+1≤(k:ℝ)^2:=by exact_mod_cast e
    linarith [Nat.le_ceil (z^2)]

def blocks (N:ℕ):=(2^(GlobalParityPrintedPadding.q N)-2-N)/80

theorem tuned (N:ℕ) (hk:16≤GlobalParityPrintedPadding.q N):
    PhysicalCells.printedK (N+80*blocks N)=(GlobalParityPrintedPadding.q N)^2:=by
  let k:=GlobalParityPrintedPadding.q N
  have room:N+2≤2^k:=by
    have h:=(GlobalParityPrintedPadding.parameters N).1
    change N≤2^k-2 at h
    have p:= (GlobalParityPrintedPadding.parameters N).2.1
    change 2^k-2+2=2^k at p
    omega
  apply actual_copies _ k hk <;>unfold blocks <;>dsimp only [k] at room ⊢ <;>omega

#print axioms actual_copies
#print axioms tuned
end Paper7.OrdinaryMenuDiagonal.RegularOrder
