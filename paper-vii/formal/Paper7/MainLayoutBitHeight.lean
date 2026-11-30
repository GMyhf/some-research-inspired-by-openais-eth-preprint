import Paper7.MainLayoutRowNorm
import Mathlib.Data.Nat.Log

/-! An explicit bit exponent for the complete source row, independent of
the number of auxiliary cells: (3+ceil(log₂(Q+1)))(4Q+3). -/

namespace Paper7.MainLayout
open scoped BigOperators

def rowMagnitude (k Q:ℕ) :=
  k.factorial*Q.factorial*(1+(1+2^Q)*(k+1)*(4*Q)^k)

def rowBits (Q:ℕ) := (3+Nat.clog 2 (Q+1))*(4*Q+3)

theorem magnitude_bits (k Q:ℕ) (le:k≤Q) (positive:0<Q) : rowMagnitude k Q≤2^(rowBits Q) := by
  let C := 8*(Q+1)
  have c0 : 2≤C := by dsimp [C]; omega
  have cover : 4*Q≤C := by dsimp [C]; omega
  have Qc : Q≤C := by omega
  have kc : k+1≤C := by dsimp [C]; omega
  have lift (x e:ℕ) (x0:x≤C) (e0:e≤Q) : x^e≤C^Q :=
    (Nat.pow_le_pow_left x0 _).trans (Nat.pow_le_pow_right (by omega) e0)
  have kf := (Nat.factorial_le_pow k).trans (lift k k (by omega) le)
  have qf := (Nat.factorial_le_pow Q).trans (lift Q Q Qc le_rfl)
  have plus : 1+2^Q≤C^(Q+1) := by
    rw [pow_succ]
    calc
      _ ≤ 2^Q*2 := by
        have p : 0<(2:ℕ)^Q := pow_pos (by decide) _
        omega
      _ ≤ _ := Nat.mul_le_mul (lift 2 Q c0 le_rfl) c0
  let prod := (1+2^Q)*(k+1)*(4*Q)^k
  have prod0 : 1≤prod := by change 0<(1+2^Q)*(k+1)*(4*Q)^k; positivity
  have items : prod≤C^(Q+1)*C*C^Q := Nat.mul_le_mul (Nat.mul_le_mul plus kc) (lift (4*Q) k cover le)
  have head : 1+prod≤C*(C^(Q+1)*C*C^Q) := by
    calc
      _ ≤ 2*prod := by omega
      _ ≤ _ := Nat.mul_le_mul c0 items
  have large : rowMagnitude k Q≤C^(4*Q+3) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul kf qf) head).trans_eq
    change C^Q*C^Q*(C*(C^(Q+1)*C*C^Q))=_
    calc
      _ = C^Q*C^Q*(C^1*(C^(Q+1)*C^1*C^Q)) := by rw [pow_one]
      _ = _ := by simp only [←pow_add]; congr 1; omega
  have bits : C≤2^(3+Nat.clog 2 (Q+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by decide : 1<2) _)
  apply large.trans
  simpa [rowBits,pow_mul] using Nat.pow_le_pow_left bits (4*Q+3)

variable {Q:ℕ} [NeZero Q] {A V I F K:Type} [LinearOrder A] [Fintype A] [Fintype V] [DecidableEq V]
variable {target:I→V} {owner:I→F}

theorem physical_bits (P:Packing (Fin Q) A V I F K target owner) (n lo k:ℕ) (extent:lo+k≤Q) (i:I) :
    (∑v,coeffNorm n (intPhysical P lo k i v))≤(2:ℤ)^rowBits Q := by
  have mag := magnitude_bits k Q (by omega) (Nat.pos_of_ne_zero (NeZero.ne _))
  have bound := physical_norm P n lo k extent i
  have hi : (rowMagnitude k Q:ℤ)≤(2:ℤ)^rowBits Q := by exact_mod_cast mag
  apply bound.trans
  simpa [rowMagnitude] using hi

end Paper7.MainLayout

#print axioms Paper7.MainLayout.physical_bits
