import Paper7.FinitePrecisionSmithCertificate
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! The computed dyadic exponents are in increasing order. A zero direction
has exponent exactly p. In the square case both coordinate matrices are invertible. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open AlgebraCapacity

theorem order_power {p k : ℕ} (hk : k≤p) : order ((2 : Word p)^k) = k := by
  have lo := (power_dvd_word hk ((2 : Word p)^k)).mp (dvd_refl _)
  apply Nat.le_antisymm _ lo
  by_contra! h
  have small : k < p := h.trans_le (order_le p _)
  have enough : 2^k < 2^p := Nat.pow_lt_pow_right (by decide) small
  have repr : ((2 : Word p)^k).val = 2^k := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.val_natCast_of_lt enough)
  have d := (pow_dvd_iff_le p ((2 : Word p)^k).val (k+1) small).mpr h
  rw [repr] at d
  have le := Nat.le_of_dvd (Nat.two_pow_pos _) d
  rw [pow_succ] at le
  have := Nat.two_pow_pos k
  omega

theorem Certificate.ordered {p m n : ℕ} {B : Rect p m n} (C : Certificate B)
    (i j : Fin C.form.k) (h : i≤j) : C.exponent i ≤ C.exponent j := by
  have cmp := (divides_iff _ _).mp (C.form.ordered i j h)
  simpa only [C.diagonal,order_power (C.bounded _)] using cmp

theorem Trace.dimension {p m n : ℕ} (T : Trace p m n) (B : Rect p m n) (h : T.Valid B) :
    (T.certificate B h).form.k = min m n := by
  induction T with
  | noRows => simp [Trace.certificate]
  | noCols => simp [Trace.certificate]
  | next g t ih =>
    change (t.certificate g.tail h.2).form.k+1 = min (_+1) (_+1)
    rw [ih,Nat.succ_min_succ]

theorem square_dimension {p n : ℕ} (B : Rect p n n) : (canonical B).form.k=n :=
  (Trace.dimension _ _ _).trans (min_self _)

theorem square_outer {p n : ℕ} (B : Rect p n n) : (canonical B).form.outer*(canonical B).form.outerInv=1 := by
  apply (Matrix.mul_eq_one_comm_of_equiv (finCongr (square_dimension B).symm)).mpr
  exact (canonical B).form.outer_left_inverse

theorem square_inner {p n : ℕ} (B : Rect p n n) : (canonical B).form.innerInv*(canonical B).form.inner=1 := by
  apply (Matrix.mul_eq_one_comm_of_equiv (finCongr (square_dimension B).symm)).mpr
  exact (canonical B).form.inner_right_inverse

theorem annihilator {p s : ℕ} (hs : s≤p) (z : Word p) :
    (2 : Word p)^s*z=0 ↔ (2 : Word p)^(p-s) ∣ z := by
  have repr : ((2^s*z.val : ℕ) : Word p) = (2 : Word p)^s*z := by simp
  rw [←repr,ZMod.natCast_eq_zero_iff,power_dvd_word (Nat.sub_le _ _),order,
    ←pow_dvd_iff_le p z.val (p-s) (Nat.sub_le _ _)]
  have e : 2^p = 2^s * 2^(p-s) := by rw [←pow_add,Nat.add_sub_of_le hs]
  calc
    _ ↔ 2^s*2^(p-s) ∣ 2^s*z.val := Iff.of_eq (congrArg (fun a : ℕ => a ∣ 2^s*z.val) e)
    _ ↔ _ := Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos s)

theorem coordinate_fiber {p s : ℕ} (hs : s≤p) (z z₀ y : Word p) (h : (2 : Word p)^s*z₀=y) :
    (2 : Word p)^s*z=y ↔ ∃ t : Word p, z = z₀+(2 : Word p)^(p-s)*t := by
  rw [←h,←sub_eq_zero,←mul_sub,annihilator hs]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,by rw [←ht]; abel⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by abel⟩

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.Certificate.ordered
#print axioms Paper7.FinitePrecision.SmithDigits.coordinate_fiber
