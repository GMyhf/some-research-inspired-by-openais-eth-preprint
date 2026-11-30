import Paper7.FinitePrecisionCyclicMaximum
import Paper7.FinitePrecisionDigit

/-! Forward differences of the complete integer shift are cyclic
differences of one fixed wrap indicator. Endpoint contents are attained
at the origin, which is essential for a terminal-prefix lower bound. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

def floorShift (s n : ℕ) : ℤ := (n/2^s : ℕ)
def shiftedTable (N s : ℕ) (x : UnaryBox N) : ℤ := floorShift s (x ()).val
def shiftDiff (s n : ℕ) : ℤ := (fwdDiff (1 : ℕ))^[n] (floorShift s) 0

theorem unary_difference (N : ℕ) (f : ℕ→ℤ) (i : UnaryBox N) :
    mixedDifference (fun x=>f (x ()).val) i=(fwdDiff (1:ℕ))^[(i ()).val] f 0 := by
  let e : UnaryBox N≃Fin N := Equiv.funUnique Unit (Fin N)
  rw [mixedDifference]
  simp only [Fintype.prod_unique]
  exact (e.sum_comp (fun j : Fin N=>differenceWeight (i ()) j*f j)).trans (difference_on_interval _ _)

theorem floor_forward (t n : ℕ) :
    fwdDiff (1:ℕ) (floorShift (t+1)) n=
      pointTable (((2^(t+1)-1:ℕ)):Word (t+1)) (n:Word (t+1)) := by
  let m := 2^(t+1)
  have hm : 1<m := by
    dsimp [m];rw [pow_succ];have := Nat.two_pow_pos t;omega
  have hlast : (n:Word (t+1))=((m-1:ℕ):Word (t+1)) ↔ n%m=m-1 := by
    rw [←(ZMod.val_injective (2^(t+1))).eq_iff,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : m-1<m)]
  change (((n+1)/m:ℕ):ℤ)-(n/m:ℕ)=if (n:Word (t+1))=((m-1:ℕ):Word (t+1)) then 1 else 0
  rw [Nat.add_div (by omega : 0<m),Nat.div_eq_of_lt hm,Nat.mod_eq_of_lt hm]
  have hlt := Nat.mod_lt n (by omega : 0<m)
  by_cases he : n%m=m-1
  · rw [if_pos (hlast.mpr he),if_pos (by omega)];push_cast;omega
  · rw [if_neg (fun h=>he (hlast.mp h)),if_neg (by omega)];simp

private theorem pull_cyclic (m n : ℕ) (f : ZMod m→ℤ) (x : ℕ) :
    (fwdDiff (1:ℕ))^[n] (fun y=>f (y:ZMod m)) x=cyclicInt m n f (x:ZMod m) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [cyclicInt,Function.iterate_succ_apply',fwdDiff] at ih ⊢
    rw [ih,ih,Nat.cast_add,Nat.cast_one]

theorem shiftDiff_cyclic (t n : ℕ) :
    shiftDiff (t+1) (n+1)=cyclicInt (2^(t+1)) n (pointTable (((2^(t+1)-1:ℕ)):Word (t+1))) 0 := by
  rw [shiftDiff,Function.iterate_succ_apply]
  rw [show fwdDiff (1:ℕ) (floorShift (t+1))=(fun n : ℕ=>pointTable (((2^(t+1)-1:ℕ)):Word (t+1)) (n:Word (t+1))) from
    funext (floor_forward t)]
  simpa using pull_cyclic (2^(t+1)) n (pointTable (((2^(t+1)-1:ℕ)):Word (t+1))) 0

def shiftEndpoint (t b : ℕ) := (b+2)*2^t

theorem endpoint_order (t b : ℕ) : shiftEndpoint t b=peak t b+1 := by
  change (b+2)*2^t=(b+2)*2^t-1+1
  exact (Nat.sub_one_add_one_eq_of_pos (by positivity)).symm

theorem shiftDiff_dvd (t n : ℕ) : (2:ℤ)^(cyclicLoss t n)∣shiftDiff (t+1) (n+1) := by
  rw [shiftDiff_cyclic];exact cyclic_dvd_at_order _ _ _ _

theorem shiftEndpoint_content (t b : ℕ) :
    (2:ℤ)^b∣shiftDiff (t+1) (shiftEndpoint t b) ∧ ¬(2:ℤ)^(b+1)∣shiftDiff (t+1) (shiftEndpoint t b) := by
  rw [endpoint_order,shiftDiff_cyclic]
  constructor
  · simpa only [loss_peak] using cyclic_dvd_at_order t (peak t b) (pointTable (((2^(t+1)-1:ℕ)):Word (t+1))) 0
  · exact peak_indicator_nondvd _ _ _ _

theorem shift_order_bound (t n : ℕ) : n+1≤shiftEndpoint t (cyclicLoss t n) := by
  rw [endpoint_order];exact Nat.succ_le_succ (order_le_peak _ _)

#print axioms shiftDiff_cyclic
#print axioms shiftEndpoint_content
#print axioms shift_order_bound

end Paper7.FinitePrecision
