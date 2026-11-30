import Paper7.AlgebraNativeWorkingWidths
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! Integer versions of the original Appendix D depth-dependent
parameters. The estimates use the actual floors and leaf threshold. -/

namespace Paper7.NativePrinted

open Finset
open scoped BigOperators

def levels (lam d : ℕ) := lam/(131072*2^d)
def exponent (lam d : ℕ) := 2*∑j∈range (d+1),levels lam j
def leafThreshold (s lam : ℕ) := (s+Nat.sqrt lam-1)/Nat.sqrt lam

theorem halves (n d : ℕ) : (∑j∈range d,n/2^j) ≤ 2*n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    have h := ih (n/2)
    have eqn : (∑j∈range d,n/2^(j+1))=∑j∈range d,(n/2)/2^j := by
      apply sum_congr rfl
      intro j _
      rw [Nat.div_div_eq_div_mul,pow_succ,mul_comm 2]
    rw [eqn,pow_zero,Nat.div_one]
    have hd := Nat.div_mul_le_self n 2
    omega

theorem exponent_bound (lam d : ℕ) : exponent lam d ≤ lam := by
  have h := halves (lam/131072) (d+1)
  have eqn : (∑j∈range (d+1),levels lam j)=∑j∈range (d+1),(lam/131072)/2^j := by
    apply sum_congr rfl
    intro j _
    exact (Nat.div_div_eq_div_mul lam 131072 (2^j)).symm
  have hd := Nat.div_mul_le_self lam 131072
  rw [exponent,eqn]
  omega

theorem threshold_covers {lam : ℕ} (positive : 0<lam) (s : ℕ) :
    s ≤ Nat.sqrt lam*leafThreshold s lam := by
  have root : 0<Nat.sqrt lam := Nat.sqrt_pos.mpr positive
  have r := Nat.mod_lt (s+Nat.sqrt lam-1) root
  have d := Nat.mod_add_div (s+Nat.sqrt lam-1) (Nat.sqrt lam)
  unfold leafThreshold
  omega

def depthCeiling (C lam : ℕ) := (2*Nat.clog 2 C+Nat.clog 2 lam+5)/6

theorem depth_power (C lam : ℕ) : C*Nat.sqrt lam ≤ 8^(depthCeiling C lam) := by
  have hc : C ≤ 2^(Nat.clog 2 C) := Nat.le_pow_clog (by decide) C
  have hl : lam ≤ 2^(Nat.clog 2 lam) := Nat.le_pow_clog (by decide) lam
  have hd : 2*Nat.clog 2 C+Nat.clog 2 lam ≤ 6*depthCeiling C lam := by
    unfold depthCeiling
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) hd
  have hsize : (C*Nat.sqrt lam)^2 ≤ 2^(2*Nat.clog 2 C+Nat.clog 2 lam) := by
    calc
      _ = C^2*(Nat.sqrt lam)^2 := mul_pow _ _ _
      _ ≤ (2^(Nat.clog 2 C))^2*2^(Nat.clog 2 lam) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) ((Nat.sqrt_le' lam).trans hl)
      _ = _ := by rw [←pow_mul,←pow_add];congr 1;omega
  have square : (8^(depthCeiling C lam))^2=2^(6*depthCeiling C lam) := by
    calc
      _ = (8^2)^(depthCeiling C lam) := by rw [←pow_mul,←pow_mul,mul_comm]
      _ = (2^6)^(depthCeiling C lam) := by norm_num
      _ = _ := (pow_mul _ _ _).symm
  have hs := hsize.trans hpow
  rw [←square] at hs
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hs

theorem depth_threshold {lam : ℕ} (positive : 0<lam) (C s : ℕ) :
    C*s ≤ 8^(depthCeiling C lam)*leafThreshold s lam := by
  have h := Nat.mul_le_mul_left C (threshold_covers positive s)
  have g := Nat.mul_le_mul_right (leafThreshold s lam) (depth_power C lam)
  nlinarith

#print axioms exponent_bound
#print axioms depth_threshold

end Paper7.NativePrinted
