import Paper7.NativeDfsAddressRate
import Paper7.CircuitBlocksRate
/-! Summable majorants for the actual active depths. Both the logarithm
of every polynomial in public dimensions and the exponent of each
rectangular cursor are absorbed by an exponentially decreasing share
of the original root budget. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open NativePrinted

def share (s l j:ℕ):ℝ:=(s:ℝ)/(Real.sqrt l*(2:ℝ)^j)

theorem share_step (s l j:ℕ):share s l (j+1)=share s l j/2:=by
  unfold share;rw [pow_succ,←mul_assoc,div_mul_eq_div_div]

theorem active_piece {s l j E C:ℕ} (lp:0<l) (up:0<levels l j) (path:8^j*E≤C*s):
    (E:ℝ)/Real.sqrt (levels l j)≤512*C*share s l j:=by
  let u:=levels l j
  have divpos:0<131072*2^j:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have rem:=Nat.mod_lt l divpos
  have eqn:=Nat.mod_add_div l (131072*2^j)
  have near:l<131072*2^j*(u+1):=by change l<131072*2^j*(l/(131072*2^j)+1);rw [Nat.mul_add,Nat.mul_one];omega
  have half:u+1≤2*u:=by change 0<u at up;omega
  have level:l≤262144*(2^j)^2*u:=by
    calc _≤131072*2^j*(u+1):=near.le
         _≤131072*2^j*(2*u):=Nat.mul_le_mul_left _ half
         _≤262144*(2^j)^2*u:=by
           have sq:2^j≤(2^j)^2:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide:1≤2)
           nlinarith only [Nat.mul_le_mul_right u (Nat.mul_le_mul_left 262144 sq)]
  have realLevel:(l:ℝ)≤262144*((2:ℝ)^j)^2*u:=by exact_mod_cast level
  have r:Real.sqrt l≤512*(2:ℝ)^j*Real.sqrt u:=by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg u)];nlinarith only [realLevel]
  have es:(E:ℝ)*(2:ℝ)^j*(2:ℝ)^j≤C*s:=by
    have a:(4:ℕ)^j*E≤C*s:=(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide:4≤8) j)).trans path
    have b:(4:ℕ)^j=(2:ℕ)^j*2^j:=by rw [←Nat.mul_pow]
    rw [b] at a;exact_mod_cast (show E*2^j*2^j≤C*s by nlinarith only [a])
  have su:0<Real.sqrt u:=Real.sqrt_pos.mpr (by exact_mod_cast up)
  have sl:0<Real.sqrt l:=Real.sqrt_pos.mpr (by exact_mod_cast lp)
  have pw:0<(2:ℝ)^j:=by positivity
  change (E:ℝ)/Real.sqrt u≤512*C*((s:ℝ)/(Real.sqrt l*(2:ℝ)^j))
  rw [←mul_div_assoc,div_le_div_iff₀ su (mul_pos sl pw)]
  have w:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r pw.le) (Nat.cast_nonneg E)
  have v:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left es (by norm_num:0≤(512:ℝ))) su.le
  nlinarith only [w,v]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.active_piece
