import Paper7.AlgebraSourceFourConcentration
import Paper7.MainSparseOptimization

/-! Concrete cubic-size room and the original inverse-number-of-cuts
margin for the full floor(N/4) source construction. -/
namespace Paper7.SourceFourSchedule
open Filter
open scoped Topology

def margin (N q : ℕ) : ℕ := N/(2000*q)

theorem ready {N q : ℕ} (positive : 0<q) (funds : 16000000*q^3 ≤ N) :
    320 ≤ N ∧ 100*q ≤ N*(N-1) ∧ 330000*q < N/4 ∧
      1000*margin N q*q ≤ N ∧ q*(N/4) ≤ (margin N q)^2 ∧
      N ≤ 4000*margin N q*q := by
  have q2 : q ≤ q^2 := by
    have h := Nat.mul_le_mul_left q (show 1≤q by omega)
    simpa only [mul_one,pow_two] using h
  have q3 : q ≤ q^3 := by
    have h := Nat.mul_le_mul_left (q^2) (show 1≤q by omega)
    rw [mul_one,←pow_succ] at h
    exact q2.trans h
  have size : 16000000*q ≤ N := (Nat.mul_le_mul_left _ q3).trans funds
  have np : 320 ≤ N := by omega
  have copy : 100*q ≤ N*(N-1) := by
    have h := Nat.mul_le_mul_left N (show 1≤N-1 by omega)
    rw [mul_one] at h
    omega
  have samples : 330000*q < N/4 := by omega
  have dp : 0<2000*q := by positivity
  have budget : (2000*q)*margin N q ≤ N := Nat.mul_div_le N (2000*q)
  have wide : 4000*q^2 ≤ margin N q := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    have eq : 4000*q^2*(2000*q) = 8000000*q^3 := by ring
    rw [eq];omega
  have mp : 1 ≤ margin N q := by
    have qq : 1≤q^2 := le_trans (by omega) q2
    omega
  have rem := Nat.mod_lt N dp
  have division := Nat.mod_add_div N (2000*q)
  change N % (2000*q)+(2000*q)*margin N q=N at division
  have rate : N ≤ 4000*margin N q*q := by nlinarith only [rem,division,mp]
  have width : 1000*margin N q*q ≤ N := by nlinarith only [budget]
  have blocks : 4*(N/4) ≤ N := Nat.mul_div_le N 4
  have transfer := Nat.mul_le_mul_left q (blocks.trans rate)
  have scale := Nat.mul_le_mul_left (margin N q) wide
  have noise : q*(N/4) ≤ (margin N q)^2 := by
    nlinarith only [transfer,scale]
  exact ⟨np,copy,samples,width,noise,rate⟩

theorem logarithmic (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → q≤C*Nat.clog 2 N → 16000000*q^3 ≤ N := by
  filter_upwards [MainSparse.clog_power_eventually (16000000*C^3) 3] with N budget q _qp cap
  calc
    16000000*q^3 ≤ 16000000*(C*Nat.clog 2 N)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left cap 3)
    _ = (16000000*C^3)*(Nat.clog 2 N)^3 := by ring
    _ ≤ N := budget

#print axioms ready
#print axioms logarithmic
end Paper7.SourceFourSchedule
