import Paper7.FinitePrecisionWord
import Paper7.WordSimulationInverse
import Mathlib.Data.Nat.Prime.Basic

/-! Truncated binary valuations and concrete integral division over Z/(2^p).
Every quotient below uses the canonical residue digits and a Newton odd inverse. -/

namespace Paper7.FinitePrecision.SmithDigits

/-- Scan the low binary digits up to the given precision. -/
def orderNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, n => if n%2 = 0 then orderNat p (n/2)+1 else 0

theorem order_le (p n : ℕ) : orderNat p n ≤ p := by
  induction p generalizing n with
  | zero => exact le_rfl
  | succ p ih =>
    simp only [orderNat]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

@[simp] theorem order_zero (p : ℕ) : orderNat p 0 = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [orderNat,ih]

/-- All admissible power-of-two divisibility tests are read by the computed order. -/
theorem pow_dvd_iff_le (p n k : ℕ) (hk : k ≤ p) : 2^k ∣ n ↔ k ≤ orderNat p n := by
  induction p generalizing n k with
  | zero =>
    have h : k=0 := by omega
    subst k
    simp [orderNat]
  | succ p ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases h : n%2 = 0
      · have hn : n = 2*(n/2) := by omega
        have hpow : 2^(k+1) = 2*2^k := by rw [pow_succ,Nat.mul_comm]
        rw [orderNat,if_pos h,Nat.succ_le_succ_iff,←ih (n/2) k (by omega),hpow]
        nth_rw 1 [hn]
        exact Nat.mul_dvd_mul_iff_left (by decide : 0<2)
      · have no : ¬ 2^(k+1) ∣ n := by
          intro hh
          exact h (Nat.dvd_iff_mod_eq_zero.mp ((dvd_pow_self 2 (by omega : k+1≠0)).trans hh))
        simp [orderNat,h,no]

def order {p : ℕ} (x : Word p) := orderNat p x.val

theorem order_eq_precision {p : ℕ} (x : Word p) : order x = p ↔ x = 0 := by
  constructor
  · intro h
    have d := (pow_dvd_iff_le p x.val p le_rfl).mpr h.ge
    have hz : x.val = 0 := by
      by_contra hn
      exact (Nat.not_le_of_gt x.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d)
    simpa using hz
  · rintro rfl
    simp [order]

/-- A right shift of a canonical word gives the actual multiplier of the pivot power. -/
def shift {p : ℕ} (k : ℕ) (x : Word p) : Word p := ((x.val / 2^k : ℕ) : Word p)

theorem power_shift {p : ℕ} (k : ℕ) (x : Word p) (h : k ≤ order x) :
    (2 : Word p)^k * shift k x = x := by
  have hd := (pow_dvd_iff_le p x.val k (h.trans (order_le _ _))).mpr h
  have he := congrArg (fun n : ℕ => (n : Word p)) (Nat.mul_div_cancel' hd)
  simpa [shift] using he

theorem divided_odd {p : ℕ} (x : Word p) (hx : x ≠ 0) : Odd (x.val / 2^order x) := by
  let s := order x
  have hs : s < p := lt_of_le_of_ne (order_le _ _) (mt (order_eq_precision x).mp hx)
  have d := (pow_dvd_iff_le p x.val s hs.le).mpr le_rfl
  by_contra hn
  have even : 2 ∣ x.val / 2^s := (Nat.not_odd_iff_even.mp hn).two_dvd
  obtain ⟨a,ha⟩ := even
  have dd : 2^(s+1) ∣ x.val := by
    refine ⟨a,?_⟩
    calc
      x.val = 2^s * (x.val / 2^s) := (Nat.mul_div_cancel' d).symm
      _ = 2^(s+1)*a := by rw [ha,pow_succ,Nat.mul_assoc]
  exact Nat.not_succ_le_self s ((pow_dvd_iff_le p x.val _ hs).mp dd)

theorem odd_inverse {p d : ℕ} (h : Odd d) :
    (d : Word p) * WordSimulation.newtonValue (d : Word p) (Nat.clog 2 p) = 1 := by
  obtain ⟨s,hs⟩ := h
  have repr := congrArg (fun n : ℕ => (n : Word p)) hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at repr
  have div : 1 - (d : Word p) = 2 * (-(s : Word p)) := by rw [repr]; ring
  have zero : (2 : Word p)^p = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^p)
  have large : (2 : Word p)^(2^(Nat.clog 2 p)) = 0 :=
    pow_eq_zero_of_le (Nat.le_pow_clog (by decide) _) zero
  have hres := WordSimulation.newton_residual (d : Word p) (Nat.clog 2 p)
  rw [div,mul_pow,large,zero_mul] at hres
  exact (sub_eq_zero.mp hres).symm

/-- The zero direction uses the multiplicative unit and its truncated exponent p. -/
def unitPart {p : ℕ} (x : Word p) := if x=0 then (1 : Word p) else shift (order x) x

def inversePart {p : ℕ} (x : Word p) := if x=0 then (1 : Word p) else
  WordSimulation.newtonValue (shift (order x) x) (Nat.clog 2 p)

theorem unit_mul_inverse {p : ℕ} (x : Word p) : unitPart x * inversePart x = 1 := by
  by_cases h : x=0
  · simp [unitPart,inversePart,h]
  · simpa only [unitPart,inversePart,if_neg h,shift] using odd_inverse (p:=p) (divided_odd x h)

theorem reconstruct {p : ℕ} (x : Word p) : (2 : Word p)^order x * unitPart x = x := by
  by_cases h : x=0
  · subst x
    simpa [unitPart,order] using (show (2 : Word p)^p = 0 from by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^p))
  · simpa [unitPart,h] using power_shift (order x) x le_rfl

def quotient {p : ℕ} (x y : Word p) := shift (order x) y * inversePart x

theorem mul_quotient {p : ℕ} (x y : Word p) (h : order x ≤ order y) :
    x * quotient x y = y := by
  calc
    x * quotient x y = ((2 : Word p)^order x * unitPart x) * (shift (order x) y * inversePart x) :=
      congrArg (fun z => z * quotient x y) (reconstruct x).symm
    _ = ((2 : Word p)^order x * shift (order x) y) * (unitPart x*inversePart x) := by ring
    _ = y := by rw [power_shift _ _ h,unit_mul_inverse,mul_one]

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.mul_quotient
#print axioms Paper7.FinitePrecision.SmithDigits.unit_mul_inverse
