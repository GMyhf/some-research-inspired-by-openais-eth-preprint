import Paper7.CircuitOracleThinWorld
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed

/-! The two prescribed C6b widths use the ceiling of the binary
logarithm of n+2 at every input length, including n=0. -/
namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open Filter Asymptotics

def height (n : ℕ):=Fields.width (n+1)
def square (n : ℕ):=(height n)^2
def root (n : ℕ):=Fields.root 1 (height n)
def exponential (n : ℕ):=2^(root n)

theorem height_exact (n : ℕ):height n=Nat.clog 2 (n+2):=by
  have high:=Fields.width_pos (n+1)
  have low:=Nat.pow_log_le_self 2 (by omega : n+1≠0)
  apply Nat.le_antisymm
  · change (n+1).log2+1≤_
    rw [Nat.succ_le_iff,Nat.lt_clog_iff_pow_lt (by decide : 1<2),Nat.log2_eq_log_two];omega
  · rw [Nat.clog_le_iff_le_pow (by decide : 1<2)];exact high

theorem positive (n : ℕ):0<height n:=by unfold height Fields.width;omega
theorem monotone_height : Monotone height:=by intro n m h;rw [height_exact,height_exact];exact Nat.clog_mono_right 2 (by omega)
theorem height_large:Tendsto height atTop atTop:=by
  apply tendsto_atTop.2;intro k
  filter_upwards [eventually_ge_atTop (2^k)] with n h
  rw [height_exact];have up: k<Nat.clog 2 (n+2):=(Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by omega)
  exact up.le
theorem height_square (n : ℕ):height (n^2)≤2*height n:=by
  have up:=Nat.le_pow_clog (by decide : 1<2) (n+2)
  rw [←height_exact] at up
  rw [height_exact (n^2),Nat.clog_le_iff_le_pow (by decide : 1<2),Nat.mul_comm,pow_mul]
  nlinarith [Nat.pow_le_pow_left up 2]
theorem lower_log (n : ℕ):Real.log ((n:ℝ)+2)≤(height n:ℝ)*Real.log 2:=by
  have up:=Nat.le_pow_clog (by decide : 1<2) (n+2)
  rw [←height_exact] at up
  have hp: (n:ℝ)+2≤(2:ℝ)^height n:=by exact_mod_cast up
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp
theorem upper_log (n : ℕ):(height n:ℝ)*Real.log 2≤Real.log ((n:ℝ)+1)+Real.log 2:=by
  have low:=Nat.pow_log_le_self 2 (by omega : n+1≠0)
  have hp: (2:ℝ)^((n+1).log2)≤(n:ℝ)+1:=by rw [Nat.log2_eq_log_two];exact_mod_cast low
  have logs:=Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at logs
  change (((n+1).log2+1:ℕ):ℝ)*Real.log 2≤_
  push_cast;linarith
theorem height_subpower (ε : ℝ) (pos : 0<ε):
    (fun n : ℕ=>(height n:ℝ)) =o[atTop] (fun n=>(n:ℝ)^ε):=by
  let c:ℝ:=(Real.log 2)⁻¹
  have H:=((ReductionLanguages.log_length_power ε pos).add (ReductionLanguages.constant_power (Real.log 2) ε pos)).const_mul_left c
  apply ReductionLanguages.nonnegative_part H (Eventually.of_forall (fun n=>Nat.cast_nonneg _))
  apply Eventually.of_forall;intro n
  change (height n:ℝ)≤(Real.log 2)⁻¹*(Real.log ((n:ℝ)+1)+Real.log 2)
  have lg:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  rw [←div_eq_inv_mul,le_div_iff₀ lg];exact upper_log n

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.height_subpower

