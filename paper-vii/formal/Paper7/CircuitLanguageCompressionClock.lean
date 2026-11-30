import Paper7.CircuitLanguageBudgets
import Paper7.ReductionPolynomialSize

/-! An original-length polynomial preparation and one weak-language
call of length linear in the integer root fit a single root-scale
clock, including the empty input and every finite exceptional length. -/
namespace Paper7.CircuitLanguages.Cost
open ReductionLanguages

theorem prepared_root {P : ℕ→ℕ} (polynomial : PolyBound P) (k C g h : ℕ) :
    ∃A B : ℕ,∀n,P n+1+C*2^(g*Fields.root k n+h)≤2^(A+B*(Fields.root k n+1)) := by
  obtain ⟨c,d,p⟩ := polynomial
  refine ⟨c+d+C+h+2,d*(k+1)+g,fun n=>?_⟩
  let r := Fields.root k n
  let z := r*(k+1)
  have repr : n≤2^z := by
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r)).le (k+1)
    exact (Fields.minima k n).1.trans (by simpa only [←pow_mul] using v)
  have successor : n+1≤2^(z+1) := by
    rw [pow_succ]
    have pos := Nat.two_pow_pos z
    omega
  have left : P n≤2^(c+(z+1)*d) := by
    rw [pow_add,pow_mul]
    exact (p n).trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=c)).le (Nat.pow_le_pow_left successor d))
  have right : C*2^(g*r+h)≤2^(C+(g*r+h)) := by
    rw [pow_add (2:ℕ) C (g*r+h)]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=C)).le
  let e := c+(z+1)*d+(C+(g*r+h))
  have l : P n≤2^e := left.trans (Nat.pow_le_pow_right (by decide) (by dsimp [e];omega))
  have v : C*2^(g*r+h)≤2^e := right.trans (Nat.pow_le_pow_right (by decide) (by dsimp [e];omega))
  have t : P n+1+C*2^(g*r+h)≤2^(e+2) := by
    rw [pow_add (2:ℕ) e 2]
    norm_num only [Nat.reducePow]
    have pos := Nat.two_pow_pos e
    omega
  refine t.trans (Nat.pow_le_pow_right (by decide) ?_)
  change e+2≤c+d+C+h+2+(d*(k+1)+g)*(r+1)
  dsimp only [e,z]
  ring_nf
  omega

end Paper7.CircuitLanguages.Cost
#print axioms Paper7.CircuitLanguages.Cost.prepared_root
