import Paper7.FinitePrecisionBinaryPanel
import Mathlib.Data.Int.ModEq

/-! Canonical signed-integer residues for the actual finite-width
arithmetic and public shift implementation, including negative inputs. -/

namespace Paper7.NumericalPrecision.BinaryTrace
open WordSimulation BinaryPanel
variable {P w r s : ℕ}

def repr (b : BitVec P) : ℤ := b.toNat

def trim (w : ℕ) (b : BitVec P) : BitVec P := (b.setWidth w).setWidth P

theorem representative (P : ℕ) (z : ℤ) : repr (BitVec.ofInt P z)≡z [ZMOD (2:ℤ)^P] := by
  rw [repr,BitVec.toNat_ofInt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Int.mod_modEq z (((2^P:ℕ)):ℤ))

theorem trim_value (h : w≤P) (b : BitVec P) : repr (trim w b)=repr b%(2:ℤ)^w := by
  unfold repr trim
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  have small:b.toNat%2^w<2^P:=
    (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.mod_eq_of_lt small,Int.natCast_emod]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

theorem trim_congr (h : w≤P) (b : BitVec P) :
    repr (trim w b)≡repr b [ZMOD (2:ℤ)^w] := by
  rw [trim_value h]
  exact Int.mod_modEq ..

theorem ring_congr (op : RingOp) (a b : BitVec P) :
    repr (op.eval a b)≡arithmetic op (repr a) (repr b) [ZMOD (2:ℤ)^P] := by
  have eq:op.eval a b=BitVec.ofInt P (arithmetic op (repr a) (repr b)):=by
    simpa only [repr,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq] using modular (B:=P) op (repr a) (repr b)
  rw [eq]
  exact representative ..

theorem shift_value (b : BitVec P) (s : ℕ) : repr (b >>> s)=repr b/(2:ℤ)^s := by
  simp only [repr,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_ediv,
    Nat.cast_pow,Nat.cast_ofNat]

theorem precision_down {a b : ℤ} (small : r≤P) (h : a≡b [ZMOD (2:ℤ)^P]) :
    a≡b [ZMOD (2:ℤ)^r] := h.of_dvd (pow_dvd_pow 2 small)

theorem public_division {a b : ℤ} (h : a≡b [ZMOD (2:ℤ)^(w+s)]) :
    a/(2:ℤ)^s≡b/(2:ℤ)^s [ZMOD (2:ℤ)^w] := by
  obtain ⟨k,hk⟩:=Int.modEq_iff_add_fac.mp h.symm
  have form:a=b+(2:ℤ)^s*((2:ℤ)^w*k):=by rw [hk,pow_add];ring
  rw [form,Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^s≠0)]
  exact Int.modEq_add_fac_self

#print axioms trim_value
#print axioms ring_congr
#print axioms public_division
end Paper7.NumericalPrecision.BinaryTrace
