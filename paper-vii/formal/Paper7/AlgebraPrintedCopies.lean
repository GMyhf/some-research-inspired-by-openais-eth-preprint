import Paper7.AlgebraPhysicalFrontier
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Use the source's ceiling of the squared real logarithm, with
an explicit sufficient threshold for its lower-order verifier cost. -/

namespace Paper7.PhysicalCells
open HCPermissions OrdinaryPermissions
open scoped Classical
noncomputable def printedK (N:ℕ):ℕ:=⌈(Real.logb 2 (N+2:ℕ))^2⌉₊

theorem copy_scale (N:ℕ) (large:200000≤Nat.clog 2 N):
    180000*(Nat.clog 2 N+1)+18≤printedK N:=by
  let x:=Real.logb 2 (N+2:ℕ)
  let L:ℝ:=Nat.clog 2 N
  have x0:0≤x:=Real.logb_nonneg (by norm_num:1<(2:ℝ)) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N])
  have up:Nat.clog 2 N≤⌈x⌉₊:=by
    dsimp [x];rw [←show ((2:ℕ):ℝ)=(2:ℝ) from rfl,Real.natCeil_logb_natCast]
    exact Nat.clog_mono_right _ (by omega)
  have ux:L≤(⌈x⌉₊:ℝ):=by dsimp only [L];exact_mod_cast up
  have cx:((⌈x⌉₊:ℕ):ℝ)<x+1:=Nat.ceil_lt_add_one x0
  have lh:(200000:ℝ)≤L:=by dsimp only [L];exact_mod_cast large
  have sq:(L-1)^2≤x^2:=(sq_le_sq₀ (by linarith) x0).mpr (by linarith)
  have base:180000*(L+1)+18≤x^2:=by nlinarith only [sq,lh,sq_nonneg (L-200000)]
  have ceilx:x^2≤((printedK N:ℕ):ℝ):=Nat.le_ceil _
  have done:=base.trans ceilx
  dsimp only [L] at done
  exact_mod_cast done

theorem printed_density {N:ℕ} (root:Fin N) (s:HCPermissions.P (K:=printedK N) (HCSwitch.loopless N)→Bool)
    (large:200000≤Nat.clog 2 N):
    2*lengthSum (F root s)≤19*P (N:=N) (K:=printedK N):=by
  have n2:2≤N:=by
    by_contra! h
    have e:Nat.clog 2 N=0:=Nat.clog_of_right_le_one (by omega) 2
    omega
  exact eventual root s n2 (copy_scale N large)

#print axioms copy_scale
#print axioms printed_density
end Paper7.PhysicalCells
