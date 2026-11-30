import Paper7.FinitePrecisionWord
import Mathlib.Tactic.LinearCombination

/-! The integral late-division recurrence. The odd denominator and the
normalized numerator occur only in its proof. Its result is checked using
the actual canonical word division with P=p+ar input bits. -/

namespace Paper7.ProductContraction

open FinitePrecision
open scoped BigOperators

def geometric {R : Type*} [Semiring R] (z : R) : ℕ→R
  | 0 => 0
  | n+1 => 1+z*geometric z n

def blend {R : Type*} [Ring R] (c v : R) : ℕ→R×R
  | 0 => (0,1)
  | n+1 => let prev := blend c v n
           (prev.2+(c-v)*prev.1,c*prev.2)

theorem blend_scale {R : Type*} [CommRing R] (c s : R) (r : ℕ) :
    c*(blend c (c*s) r).1=c^r*geometric (1-s) r ∧ (blend c (c*s) r).2=c^r := by
  induction r with
  | zero => simp [blend,geometric]
  | succ r ih =>
    simp only [blend,geometric,pow_succ,ih.2]
    constructor
    · calc
        _ = c^r*c+(c-c*s)*(c*(blend c (c*s) r).1) := by ring
        _ = _ := by rw [ih.1];ring
    · ring

theorem geometric_inverse {R : Type*} [CommRing R] (s : R) (r : ℕ) :
    s*geometric (1-s) r=1-(1-s)^r := by
  induction r with
  | zero => simp [geometric]
  | succ r ih =>
    simp only [geometric,pow_succ]
    calc
      _ = s+(1-s)*(s*geometric (1-s) r) := by ring
      _ = _ := by rw [ih];ring

theorem geometric_sum {R : Type*} [CommSemiring R] (z : R) (r : ℕ) :
    geometric z r=∑j∈Finset.range r,z^j := by
  induction r with
  | zero => simp [geometric]
  | succ r ih =>
    simp only [geometric,ih,Finset.mul_sum,←pow_succ',Finset.sum_range_succ',pow_zero]
    ring

theorem inverse_at_precision (s : ℤ) (hs : Odd s) (r : ℕ) :
    s*geometric (1-s) r ≡ 1 [ZMOD (2:ℤ)^r] := by
  obtain ⟨j,hj⟩ := hs
  rw [geometric_inverse,Int.modEq_iff_dvd]
  have he : 1-s=2*(-j) := by omega
  rw [he,mul_pow]
  exact ⟨(-j)^r,by ring⟩

private theorem canonical (w : ℕ) (z : ℤ) : ((z : Word w).val : ℤ) ≡ z [ZMOD (2:ℤ)^w] := by
  have h := (ZMod.intCast_eq_intCast_iff ((z : Word w).val : ℤ) z (2^w)).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (z : Word w))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

/-- C=2^a, V=C*s and U=C*2^B*t. The normalized port identity is required
only modulo 2^r, and no rational or modular factorization of raw integer
lifts is assumed. -/
theorem public_terminal (a B r : ℕ) (t s z U V : ℤ) (hs : Odd s)
    (hv : V=(2:ℤ)^a*s) (hu : U=(2:ℤ)^a*2^B*t)
    (hid : t≡s*z [ZMOD (2:ℤ)^r]) :
    let p := B+r
    let N := U*(blend ((2:ℤ)^a) V r).1
    2^(a*r)∣(N : Word (a*r+p)).val ∧
      publicShift p (a*r) (N : Word (a*r+p)) = (((2:ℤ)^B*z : ℤ) : Word p) := by
  dsimp only
  let c := (2:ℤ)^a
  let G := geometric (1-s) r
  have hg : s*G≡1 [ZMOD (2:ℤ)^r] := inverse_at_precision s hs r
  have htg : t*G≡z [ZMOD (2:ℤ)^r] := calc
    t*G ≡ (s*z)*G [ZMOD (2:ℤ)^r] := hid.mul_right G
    _ = z*(s*G) := by ring
    _ ≡ z*1 [ZMOD (2:ℤ)^r] := hg.mul_left z
    _ = z := mul_one _
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp htg
  have he : U*(blend c V r).1 = (2:ℤ)^(a*r)*2^B*(t*G) := calc
    _ = 2^B*t*(c*(blend c (c*s) r).1) := by rw [hv,hu];dsimp only [c];ring
    _ = _ := by rw [(blend_scale c s r).1];dsimp [c,G];rw [←pow_mul];ring
  apply (wordShift_iff (B+r) (a*r) ((2:ℤ)^B*z) _).mpr
  apply (canonical _ _).trans
  rw [Int.modEq_iff_dvd,he,pow_add,pow_add]
  exact ⟨k,by linear_combination ((2:ℤ)^(a*r)*2^B)*hk⟩

#print axioms blend_scale
#print axioms inverse_at_precision
#print axioms public_terminal

end Paper7.ProductContraction
