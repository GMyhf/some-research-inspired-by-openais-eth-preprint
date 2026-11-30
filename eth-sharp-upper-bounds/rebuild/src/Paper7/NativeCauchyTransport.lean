import Paper7.NativeWordJetCoordinates
import Paper7.FinitePrecisionNativeModes

/-! The exact original Cauchy kernel, ratio and modes commute with
the canonical ring equivalence. This includes total unit inversion. -/
namespace Paper7.NativeWordJet
open NativeCauchy FinitePrecision
open scoped BigOperators

theorem ring_inverse {A B:Type} [CommRing A] [CommRing B]
    (φ:A≃+*B) (x:A):φ (Ring.inverse x)=Ring.inverse (φ x):=by
  classical
  by_cases hx:IsUnit x
  · have hu:IsUnit (φ x):=hx.map φ
    have h:φ (Ring.inverse x)*φ x=1:=by
      rw [←map_mul,Ring.inverse_mul_cancel _ hx,map_one]
    exact ((Ring.eq_mul_inverse_iff_mul_eq _ (1:B) _ hu).mpr h).trans (one_mul _)
  · have hn:¬IsUnit (φ x):=by
      intro h
      have hh:=h.map φ.symm
      exact hx (by simpa only [RingEquiv.symm_apply_apply] using hh)
    rw [Ring.inverse_non_unit _ hx,map_zero,Ring.inverse_non_unit _ hn]

theorem map_probe {A B:Type} [CommRing A] [CommRing B]
    (φ:A≃+*B) {p:ℕ} (C T O:Word p) (z:A):
    φ (probe A C T O z)=probe B C T O (φ z):=by
  simp only [probe,map_mul,ring_inverse,map_intCast,map_natCast,map_prod,map_add]

theorem map_ratio {A B:Type} [CommRing A] [CommRing B]
    (φ:A≃+*B) {p:ℕ} (T O:Word p) (stride:ℕ) (z:A):
    φ (ratio T O stride z)=ratio T O stride (φ z):=by
  simp only [ratio,deltaUnit,map_mul,ring_inverse,map_intCast,map_natCast,map_add]

theorem map_mode {A B:Type} [CommRing A] [CommRing B]
    (φ:A≃+*B) {p:ℕ} (C T O:Word p) (stride count:ℕ) (z:A):
    φ (mode C T O stride count z)=mode C T O stride count (φ z):=by
  simp only [mode,map_mul,map_probe,map_pow,map_ratio]

#print axioms ring_inverse
#print axioms map_probe
#print axioms map_mode
end Paper7.NativeWordJet
