import Paper7.AlgebraNativeOneWay
import Paper7.MainSparseOptimization

/-! A quantified version of exp(Omega(log N / log log N)). The threshold
depends only on the displayed public polynomial and depth constants. -/

namespace Paper7.NativeOneWay

open Filter
open scoped Topology

theorem finite_dimension (N A B h d D L : ℕ) (large : 2≤N)
    (price : N≤A*(h+1)^(d+1)*B) (small : A^2*B^2≤N) (depth : d+1≤D*L) :
    2^(Nat.clog 2 N/(4*D*L))≤h+1 := by
  have square := Nat.pow_le_pow_left price 2
  have first : N*N≤N*(h+1)^(2*(d+1)) := by
    calc
      N*N=N^2 := by ring
      _ ≤ (A*(h+1)^(d+1)*B)^2 := square
      _ = (A^2*B^2)*(h+1)^(2*(d+1)) := by rw [mul_pow,mul_pow,←pow_mul];ring
      _ ≤ _ := Nat.mul_le_mul_right _ small
  have nbound : N≤(h+1)^(2*(d+1)) := Nat.le_of_mul_le_mul_left first (by omega)
  let q:=Nat.clog 2 N/(4*D*L)
  have cost : q*(4*D*L)≤Nat.clog 2 N := Nat.div_mul_le_self _ _
  have half : 2*(q*(2*(d+1)))≤Nat.clog 2 N := calc
    _ = 4*q*(d+1) := by ring
    _ ≤ 4*q*(D*L) := Nat.mul_le_mul_left _ depth
    _ = q*(4*D*L) := by ring
    _ ≤ _ := cost
  have pos:=Nat.clog_pos (by decide : 1<2) large
  have exponent : q*(2*(d+1))<Nat.clog 2 N := by omega
  by_contra! below
  have e : (h+1)^(2*(d+1))≤2^(q*(2*(d+1))) := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left below.le (2*(d+1))
  have ltN := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp exponent
  exact (not_lt_of_ge (nbound.trans e)) ltN

theorem polylog_dimension (A C r D : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀h d B : ℕ,N≤A*(h+1)^(d+1)*B → B≤C*(Nat.clog 2 N)^r →
      d+1≤D*Nat.clog 2 (Nat.clog 2 N) →
      2^(Nat.clog 2 N/(4*D*Nat.clog 2 (Nat.clog 2 N)))≤h+1 := by
  filter_upwards [MainSparse.clog_power_eventually (A^2*C^2) (2*r),eventually_ge_atTop 2]
    with N bound large
  intro h d B price bits depth
  have small : A^2*B^2≤N := by
    calc
      _ ≤ A^2*(C*(Nat.clog 2 N)^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits 2)
      _ = (A^2*C^2)*(Nat.clog 2 N)^(2*r) := by rw [mul_pow,←pow_mul];ring
      _ ≤ _ := bound
  exact finite_dimension N A B h d D (Nat.clog 2 (Nat.clog 2 N)) large price small depth

theorem logarithmic_input (N h P A e : ℕ) (large : 2≤N) (hh : h≤N) (hp : P≤A*N^e) :
    Nat.clog 2 (2+h+P) ≤ Nat.clog 2 (A+3)+(e+1)*Nat.clog 2 N := by
  have ns : N≤N^(e+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤N) (show 1≤e+1 by omega)
  have prev : N^e≤N^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have input : 2+h+P≤(A+3)*N^(e+1) := by
    have pm:=hp.trans (Nat.mul_le_mul_left A prev)
    nlinarith
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  calc
    _ ≤ (A+3)*N^(e+1) := input
    _ ≤ (2^Nat.clog 2 (A+3))*(2^Nat.clog 2 N)^(e+1) := Nat.mul_le_mul
      (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = _ := by rw [←pow_mul,pow_add,Nat.mul_comm (e+1)]

theorem receiver_polylog (N h P c A e C r : ℕ) (large : 2≤N)
    (hh : h≤N) (hp : P≤A*N^e) (hc : c≤C*(Nat.clog 2 N)^r) :
    4+2*c+3*Nat.clog 2 (2+h+P) ≤
      (4+2*C+3*Nat.clog 2 (A+3)+3*(e+1))*(Nat.clog 2 N)^(max r 1) := by
  let l:=Nat.clog 2 N
  let m:=l^(max r 1)
  have lpos : 1≤l := Nat.clog_pos (by decide) large
  have mpos : 1≤m := Nat.one_le_pow _ _ lpos
  have lm : l≤m := by
    simpa only [pow_one] using Nat.pow_le_pow_right lpos (le_max_right r 1)
  have rm : l^r≤m := Nat.pow_le_pow_right lpos (le_max_left r 1)
  have cb : c≤C*m := hc.trans (Nat.mul_le_mul_left _ rm)
  have hb := logarithmic_input N h P A e large hh hp
  have cm := Nat.mul_le_mul_left (4+3*Nat.clog 2 (A+3)) mpos
  have em := Nat.mul_le_mul_left (3*(e+1)) lm
  dsimp only [l] at em
  change 4+2*c+3*Nat.clog 2 (2+h+P) ≤ (4+2*C+3*Nat.clog 2 (A+3)+3*(e+1))*m
  nlinarith

#print axioms finite_dimension
#print axioms polylog_dimension
#print axioms receiver_polylog

end Paper7.NativeOneWay
