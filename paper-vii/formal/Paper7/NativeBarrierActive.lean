import Paper7.NativeBarrierGeometry
import Paper7.AlgebraPlacementBipartite

namespace Paper7.NativeBarrierGeometry
open Filter
open scoped Topology

theorem active (h:ℕ) (large:4≤h) (logbig:4≤logarithm h):
    NativePrinted.leafThreshold (h^2) (logarithm h)<mass h:=by
  let u:=Nat.sqrt (logarithm h)
  have ulo:2≤u:=Nat.le_sqrt'.mpr logbig
  have small:=twice_block h large
  have close:=(size h large).2.1
  have gap:h^2+2≤2*mass h:=by nlinarith
  have mp:1≤mass h:=by nlinarith
  have sub:mass h-1+1=mass h:=Nat.sub_add_cancel mp
  have boost:2*(mass h-1)≤u*(mass h-1):=Nat.mul_le_mul_right _ ulo
  have cut:h^2+u-1+1=h^2+u:=Nat.sub_add_cancel (by omega)
  unfold NativePrinted.leafThreshold
  apply (Nat.div_lt_iff_lt_mul (by change 0<u;omega)).mpr
  change h^2+u-1<mass h*u
  nlinarith

theorem degree_power (h:ℕ) (large:4≤h):(2*h)^10≤(h^2)^9:=by
  have base:(2:ℕ)^10≤h^8:=by
    calc
      2^10≤4^8:=by decide
      _≤h^8:=Nat.pow_le_pow_left large 8
  calc
    (2*h)^10=2^10*h^10:=mul_pow _ _ _
    _≤h^8*h^10:=Nat.mul_le_mul_right _ base
    _=(h^2)^9:=by ring

theorem degree_bound (h:ℕ) (large:4≤h):2*h≤⌈((h^2:ℕ):ℝ)^(9/10:ℝ)⌉₊:=by
  have le_:=Placement.degree_real (degree_power h large)
  have le_ceil:(((2*h:ℕ):ℝ))≤(⌈((h^2:ℕ):ℝ)^(9/10:ℝ)⌉₊:ℝ):=
    le_.trans (Nat.le_ceil _)
  exact_mod_cast le_ceil

theorem eventual_active:∀ᶠ h:ℕ in atTop,
    0<exponent h ∧ 2*h≤copies h ∧ NativePrinted.leafThreshold (h^2) (logarithm h)<mass h ∧
      mass h≤h^2 ∧ h^2≤2*mass h ∧ 2*h+1≤h^2 ∧ 2*h≤⌈((h^2:ℕ):ℝ)^(9/10:ℝ)⌉₊:=by
  filter_upwards [eventual_parameters] with h ready
  have logbig:4≤logarithm h:=by have:=ready.2.1;unfold exponent at this;omega
  exact ⟨ready.2.1,ready.2.2.1,active h ready.1 logbig,ready.2.2.2.1,ready.2.2.2.2.1,
    ready.2.2.2.2.2,degree_bound h ready.1⟩

end Paper7.NativeBarrierGeometry
#print axioms Paper7.NativeBarrierGeometry.eventual_active
