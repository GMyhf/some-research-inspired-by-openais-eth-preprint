import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A product of locally formed words packs their sum when the common
coefficient is square-zero.  No claim about arbitrary source packet values
or the complexity of a subsequent decoder is formalized here. -/

namespace NativeComplexity.Packing

open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem pair_pack (B u v : R) (hB : B * B = 0) :
    (1 + B * u) * (1 + B * v) = 1 + B * (u + v) := by
  calc
    (1 + B * u) * (1 + B * v) = 1 + B * (u + v) + (B * B) * (u * v) := by ring
    _ = 1 + B * (u + v) := by rw [hB]; ring

theorem finite_pack {ι : Type*} (s : Finset ι) (B : R) (u : ι → R)
    (hB : B * B = 0) :
    ∏ i ∈ s, (1 + B * u i) = 1 + B * ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [ih, pair_pack B (u a) (∑ i ∈ s, u i) hB]

theorem power_square_zero (P : ℕ) :
    ((2 : ZMod (2^(P+P)))^P) * ((2 : ZMod (2^(P+P)))^P) = 0 := by
  rw [← pow_add]
  norm_cast
  exact ZMod.natCast_self (2^(P+P))

theorem word_pack {ι : Type*} (s : Finset ι) (P : ℕ)
    (u : ι → ZMod (2^(P+P))) :
    ∏ i ∈ s, (1 + (2 : ZMod (2^(P+P)))^P * u i) =
      1 + (2 : ZMod (2^(P+P)))^P * ∑ i ∈ s, u i := by
  exact finite_pack s _ u (power_square_zero P)

#print axioms pair_pack
#print axioms finite_pack
#print axioms power_square_zero
#print axioms word_pack

end NativeComplexity.Packing
