import Paper7.NativeBarrierHost
import Paper7.MainSparseOptimization
import Paper7.AlgebraNativePrintedParameters

namespace Paper7.NativeBarrierGeometry
open Filter
open scoped Topology

def logarithm (h:ℕ):=Nat.clog 2 (h^2)
def exponent (h:ℕ):=2*(logarithm h/131072)
def packet (h:ℕ):=2^exponent h
def classes (h:ℕ):=64^(2*exponent h)
def block (h:ℕ):=classes h*packet h
def copies (h:ℕ):=h^2/block h
def height (h:ℕ):=packet h*copies h
def mass (h:ℕ):=classes h*height h

theorem block_power (h:ℕ):block h=2^(13*exponent h):=by
  change (2^6:ℕ)^(2*exponent h)*2^exponent h=_
  rw [←pow_mul,←pow_add]
  congr 1
  omega
theorem block_pos (h:ℕ):0<block h:=by rw [block_power];positivity
theorem mass_value (h:ℕ):mass h=block h*(h^2/block h):=by
  unfold mass height copies block
  ring

theorem block_four (h:ℕ) (large:2≤h):(block h)^4≤h:=by
  have pos:1<h^2:=by nlinarith
  have lp:0<logarithm h:=Nat.clog_pos (by decide) pos
  have lower:2^(logarithm h-1)<h^2:=Nat.pow_pred_clog_lt_self (by decide) pos
  have exp_:13*exponent h*8≤logarithm h-1:=by unfold exponent;omega
  have power:(block h)^8≤h^2:=by
    rw [block_power,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) exp_).trans lower.le
  apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
  simpa only [←pow_mul] using power

theorem twice_block (h:ℕ) (large:4≤h):2*block h≤h:=by
  have upper:=block_four h (by omega)
  have positive:=block_pos h
  by_cases single:block h=1
  · omega
  · have two:2≤block h:=by omega
    have square:2*block h≤(block h)^2:=by nlinarith
    have fourth:(block h)^2≤(block h)^4:=Nat.pow_le_pow_right (by omega) (by decide)
    exact square.trans (fourth.trans upper)

theorem capacity (h:ℕ) (large:4≤h):2*h≤copies h:=by
  have small:=twice_block h large
  unfold copies
  apply (Nat.le_div_iff_mul_le (block_pos h)).mpr
  nlinarith

theorem size (h:ℕ) (large:4≤h):mass h≤h^2 ∧ h^2<mass h+block h ∧ h^2≤2*mass h:=by
  have rem:h^2%block h<block h:=Nat.mod_lt _ (block_pos h)
  have sum:h^2%block h+mass h=h^2:=by
    rw [mass_value]
    exact Nat.mod_add_div _ _
  have small:=twice_block h large
  have hh:h≤h^2:=by nlinarith
  omega

theorem root_exponent (h:ℕ):NativePrinted.exponent (logarithm h) 0=exponent h:=by
  simp [NativePrinted.exponent,NativePrinted.levels,exponent]

theorem eventual_parameters:∀ᶠ h:ℕ in atTop,
    4≤h ∧ 0<exponent h ∧ 2*h≤copies h ∧ mass h≤h^2 ∧ h^2≤2*mass h ∧ 2*h+1≤h^2:=by
  have square:Tendsto (fun h:ℕ=>h^2) atTop atTop:=
    tendsto_atTop_mono (fun h=>show h≤h^2 by nlinarith) tendsto_id
  have logs:Tendsto logarithm atTop atTop:=MainSparse.clog_atTop.comp square
  filter_upwards [logs.eventually (eventually_ge_atTop 131072),eventually_ge_atTop 4] with h logh hh
  have exp_:0<exponent h:=by unfold exponent;omega
  exact ⟨hh,exp_,capacity h hh,(size h hh).1,(size h hh).2.2,by nlinarith⟩

end Paper7.NativeBarrierGeometry
#print axioms Paper7.NativeBarrierGeometry.eventual_parameters
