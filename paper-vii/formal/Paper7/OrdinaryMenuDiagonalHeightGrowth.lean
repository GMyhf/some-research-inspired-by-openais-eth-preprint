import Paper7.OrdinaryMenuDiagonalClassHeight

/-! On the counterexample's original doubled logarithmic clock, the true cell height eventually exceeds every fixed multiple of the core wire count. Both wire-scale bounds use the exact target printed for that clock. -/
namespace Paper7.OrdinaryMenuDiagonal.Schedule
open PermissionUniversalSchedule

theorem square_lower (s h:ℕ):3*32^2*(input s h)^2≤mass (lam s h):=by
  obtain ⟨positive,lo,_⟩:=fit_log s h
  have twice:(2^(half s h-1))*2=2^half s h:=by
    rw [←pow_succ,show half s h-1+1=half s h by omega]
  have lower:32*input s h≤2^(half s h-1):=by omega
  have exponent:(2^(half s h-1):ℕ)^2=2^(lam s h-2):=by
    rw [←pow_mul]
    congr 1
    unfold lam
    omega
  have sq:=Nat.pow_le_pow_left lower 2
  rw [mul_pow,exponent] at sq
  unfold mass
  omega

theorem actual_quadratic (s h:ℕ):
    3*32^2*(input s h)^2≤mass (lam s h) ∧ mass (lam s h)≤3*128^2*(input s h)^2:=
  ⟨square_lower s h,square s h⟩

theorem class_dominates (s h:ℕ) (active:2≤dim s h):
    2^(dim s h)*(2*h+1)≤classHeight s h:=by
  have old:2*h+1≤q s h:=by
    have lo:64*input s h≤q s h:=(ample s h active).1
    unfold input at lo
    omega
  have width:2^(dim s h)≤4*(2^(dim s h))^3:=by
    let L:=2^(dim s h)
    have grow:L≤L^3:=Nat.le_self_pow (by decide : 3≠0) L
    exact grow.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact (Nat.mul_le_mul width old).trans_eq (class_height s h active).symm

theorem every_ratio (C:ℕ):∃threshold:ℕ,∀s h:ℕ,threshold ≤ input s h→
    C*(2*h+1)<classHeight s h:=by
  refine ⟨2^(131072*(C+2)),?_⟩
  intro s h large
  have cap:input s h≤64*input s h:=Nat.le_mul_of_pos_left _ (by decide)
  have powers:2^(131072*(C+2))≤(2:ℕ)^half s h:=large.trans (cap.trans (fit_log s h).2.1)
  have levels:131072*(C+2)≤half s h:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powers
  have ample_:C+2≤dim s h:=by unfold dim lam;omega
  have above:C<2^(dim s h):=(Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (show C≤dim s h by omega))
  exact (Nat.mul_lt_mul_of_pos_right above (by omega : 0<2*h+1)).trans_le (class_dominates s h (by omega))

#print axioms actual_quadratic
#print axioms class_dominates
#print axioms every_ratio
end Paper7.OrdinaryMenuDiagonal.Schedule
