import TruncatedProbeMenu
import Paper7.FinitePrecisionEffective
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! Reduction of the actual odd localization of the integers, including
its kernel, precision compatibility and pointwise legal exact division. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base oddDenominators reduce)

theorem reduce_narrow {h w : ℕ} (hw:h≤w) (z : Base) :
    narrow hw (reduce w z)=reduce h z := by
  have e : (narrow hw).comp (reduce w)=reduce h :=
    IsLocalization.ringHom_ext oddDenominators (Subsingleton.elim _ _)
  exact RingHom.congr_fun e z

private theorem reduce_two (w : ℕ) : reduce w (2:Base)=(2:Word w) := map_natCast (reduce w) 2

theorem reduce_zero_iff (a : ℕ) (z : Base) : reduce a z=0 ↔ (2:Base)^a∣z := by
  constructor
  · intro hz
    obtain ⟨⟨n,d⟩,hn⟩ := IsLocalization.surj oddDenominators z
    have e := congrArg (reduce a) hn
    have he : (n:Word a)=0 := by
      simpa [map_mul,hz] using e.symm
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n (2^a)).mp he
    refine ⟨IsLocalization.mk' Base v d,?_⟩
    apply (IsLocalization.map_units Base d).mul_right_cancel
    calc
      z * algebraMap ℤ Base (d:ℤ) = (n:Base) := by simpa only [eq_intCast] using hn
      _ = (2:Base)^a * (v:Base) := by rw [hv];push_cast;rfl
      _ = ((2:Base)^a * IsLocalization.mk' Base v d) * algebraMap ℤ Base (d:ℤ) := by
        rw [mul_assoc,IsLocalization.mk'_spec,eq_intCast]
  · rintro ⟨v,rfl⟩
    have h : (2:Word a)^a=0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^a)
    rw [map_mul,map_pow,reduce_two,h,zero_mul]

theorem scaled_word (p a : ℕ) (v : Base) :
    2^a∣(reduce (a+p) ((2:Base)^a*v)).val ∧
    publicShift p a (reduce (a+p) ((2:Base)^a*v))=reduce p v := by
  let m := (reduce (a+p) v).val
  have he : reduce (a+p) ((2:Base)^a*v)=((2^a*m:ℕ):Word (a+p)) := by
    simp [m,map_pow,reduce_two]
  have hn : (m : Word p)=reduce p v := by
    rw [←reduce_narrow (Nat.le_add_left p a) v,EffectivePrecision.narrow_val]
  rw [he,EffectivePrecision.publicShift_nat]
  constructor
  · rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_add_right a p))).mpr (dvd_mul_right _ _)
  · rwa [Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

theorem word_divisible_iff (p a : ℕ) (z : Base) :
    2^a∣(reduce (a+p) z).val ↔ (2:Base)^a∣z := by
  rw [←reduce_zero_iff,←reduce_narrow (Nat.le_add_right a p),EffectivePrecision.narrow_val,ZMod.natCast_eq_zero_iff]

#print axioms reduce_zero_iff
#print axioms scaled_word
#print axioms word_divisible_iff

end Paper7.PromisePrecision
