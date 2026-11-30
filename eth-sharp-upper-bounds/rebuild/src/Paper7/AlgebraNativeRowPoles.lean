import Paper7.AlgebraPrecisionBudget

/-! The coefficients of the printed quotient-jet row, before combining
the reciprocal coefficients into the Hermite linear functional. The
budget is the maximum of the actual dyadic poles, not a guessed uniform
precision increment. -/

namespace Paper7.NativeRow

open NativeCauchy NativePole NativeMesh NativeChart NativeIntegral NativeBudget
open scoped BigOperators

noncomputable def pole (x : ℚ) : ℕ := (-padicValRat 2 x).toNat

theorem pole_le {x : ℚ} {b : ℕ} (h : -(b : ℤ) ≤ padicValRat 2 x) : pole x ≤ b := by
  unfold pole
  omega

theorem pole_clears (x : ℚ) : (2 : ℚ)^(pole x)*x ∈ O := by
  apply clear
  have h := Int.self_le_toNat (-padicValRat 2 x)
  unfold pole
  omega

theorem clears_above (x : ℚ) {b : ℕ} (h : pole x ≤ b) : (2 : ℚ)^b*x ∈ O := by
  have eqn : (2 : ℚ)^b*x = (2 : ℚ)^(b-pole x)*((2 : ℚ)^(pole x)*x) := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h]
  rw [eqn]
  exact O.mul_mem (O.pow_mem ⟨(2 : TruncatedProbeMenu.Base),map_natCast rationalMap 2⟩ _) (pole_clears x)

theorem product_bound (v : ℚ) (z : ℤ) (s j b : ℕ)
    (hv : -(b : ℤ) ≤ padicValRat 2 v) :
    pole (v*((z : ℚ)/(2 : ℚ)^s)^j) ≤ b+s*j := by
  by_cases vv : v=0
  · simp [vv,pole]
  by_cases zz : z=0
  · subst z
    cases j with
    | zero => simpa using pole_le hv
    | succ j => simp [pole]
  have nz : (z : ℚ)≠0 := by exact_mod_cast zz
  have nd : (2 : ℚ)^s≠0 := pow_ne_zero _ (by norm_num)
  apply pole_le
  rw [padicValRat.mul vv (pow_ne_zero _ (div_ne_zero nz nd)),
    padicValRat.pow (div_ne_zero nz nd),padicValRat.div nz nd,
    padicValRat.pow (by norm_num : (2 : ℚ)≠0),
    show padicValRat 2 (2 : ℚ)=1 from padicValRat.self (p:=2) (by decide),
    padicValRat.of_int]
  push_cast
  nlinarith [show (0 : ℤ) ≤ padicValInt 2 z from Nat.cast_nonneg _]

variable {a u M : ℕ}

noncomputable def coefficient (M : ℕ) (t : Points a u) (j : Fin (count (height M u) t)) : ℚ :=
  (NativeBasis.mask value (count (height M u)) t).eval 0 *
    (-value t/period a)^j.val

theorem coefficient_bound (t : Points a u) (hu : u ≤ M)
    (j : Fin (count (height M u) t)) :
    pole (coefficient M t j) ≤ 6*height M u*scale t+4*M*(a+1) := by
  have h := product_bound (originMultiplier (NativePackets.origin a) t.val (height M u) u)
    (-node (NativePackets.origin a) t.val) (a+1) j.val
    (6*height M u*scale t) (NativeLoss.source_lower t (height M u))
  have jc := j.isLt.le.trans (count_le t hu)
  have hmul := Nat.mul_le_mul_left (a+1) jc
  have hh : pole (coefficient M t j) ≤ 6*height M u*scale t+(a+1)*j.val := by
    simpa only [coefficient,mask_zero,value,period,Int.cast_neg] using h
  exact hh.trans (by nlinarith)

theorem coefficient_extra (t : Points a u) (hu : u ≤ M)
    (j : Fin (count (height M u) t)) : pole (coefficient M t j) ≤ extra M t := by
  apply (coefficient_bound t hu j).trans
  unfold extra
  nlinarith

abbrev Index (a u M : ℕ) := (t : Points a u) × Fin (count (height M u) t)

noncomputable def budget (a u M : ℕ) : ℕ :=
  Finset.univ.sup (fun i : Index a u M => pole (coefficient M i.1 i.2))

theorem pole_budget (i : Index a u M) : pole (coefficient M i.1 i.2) ≤ budget a u M :=
  Finset.le_sup (f:=fun i : Index a u M => pole (coefficient M i.1 i.2)) (Finset.mem_univ i)

theorem budget_le (hu : u ≤ M) : budget a u M ≤ 6*height M u*2^a+4*M*(a+1) := by
  apply Finset.sup_le
  intro i _
  have scale_le : scale i.1 ≤ 2^a := Nat.div_le_self _ _
  exact (coefficient_bound i.1 hu i.2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (6*height M u) scale_le) _)

#print axioms coefficient_bound
#print axioms coefficient_extra
#print axioms budget_le

end Paper7.NativeRow
