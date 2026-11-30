import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace ETHSharpOuter

def quota (L : ℕ) : ℕ := Nat.sqrt L + 1
def dyadicIndex (L : ℕ) : ℕ := Nat.clog 2 (quota L)
def dyadicDen (L : ℕ) : ℕ := 2 ^ dyadicIndex L

theorem quota_pos (L : ℕ) : 0 < quota L := by simp [quota]
theorem quota_le_dyadic (L : ℕ) : quota L ≤ dyadicDen L :=
  Nat.le_pow_clog (by decide) _
theorem dyadic_le_twice_quota (L : ℕ) : dyadicDen L ≤ 2 * quota L := by
  unfold dyadicDen dyadicIndex
  cases he : Nat.clog 2 (quota L) with
  | zero => simp; have := quota_pos L; omega
  | succ j =>
    have hb : 1 < quota L := by
      by_contra! h
      have hh : quota L = 1 := by have := quota_pos L; omega
      simp [hh] at he
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hb
    rw [he, Nat.pred_succ] at h
    rw [pow_succ]
    omega
theorem index_le (L : ℕ) : dyadicIndex L ≤ L := by
  unfold dyadicIndex
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have h := Nat.sqrt_le_self L
  change Nat.sqrt L + 1 ≤ 2^L
  have hp := L.lt_two_pow_self
  omega
theorem sharp_integer_exponent (n L : ℕ) :
    n / dyadicDen L ≤ n / quota L :=
  Nat.div_le_div_left (quota_le_dyadic L) (quota_pos L)
theorem dyadic_parameter_scale (L A M : ℕ)
    (hM : M ≤ A * dyadicDen L * (dyadicIndex L + 1)) :
    M ≤ (2*A) * (L+1)^2 := by
  apply hM.trans
  have hq : quota L ≤ L+1 := Nat.add_le_add_right (Nat.sqrt_le_self L) _
  have hd := (dyadic_le_twice_quota L).trans (Nat.mul_le_mul_left 2 hq)
  calc
    _ ≤ A * (2*(L+1)) * (L+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A hd) (Nat.add_le_add_right (index_le L) 1)
    _ = _ := by ring

theorem square_strict (L : ℕ) : L < (dyadicDen L)^2 := by
  have a : L < (quota L)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  exact a.trans_le (Nat.pow_le_pow_left (quota_le_dyadic L) 2)
theorem square_upper (L : ℕ) (h : 0 < L) : (dyadicDen L)^2 ≤ 16*L := by
  have s : 0 < Nat.sqrt L := Nat.sqrt_pos.mpr h
  have q : quota L ≤ 2*Nat.sqrt L := by unfold quota; omega
  have d : dyadicDen L ≤ 4*Nat.sqrt L := by
    have hq := Nat.mul_le_mul_left 2 q
    have hd := dyadic_le_twice_quota L
    omega
  have e := Nat.pow_le_pow_left d 2
  have t := Nat.mul_le_mul_left 16 (Nat.sqrt_le' L)
  calc
    _ ≤ (4*Nat.sqrt L)^2 := e
    _ = 16*(Nat.sqrt L)^2 := by rw [mul_pow]; norm_num
    _ ≤ _ := t

#print axioms square_strict
#print axioms square_upper
#print axioms quota_le_dyadic
#print axioms dyadic_le_twice_quota
#print axioms index_le
#print axioms sharp_integer_exponent
#print axioms dyadic_parameter_scale

end ETHSharpOuter

