import Paper7.AlgebraJet
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-! The unramified ring is given by its standard finite presentation at
precision p: a monic polynomial over Z/(2^p) with irreducible reduction.
No principle about numbers of generators or cut capacities is postulated. -/

namespace Paper7.AlgebraCapacity

open Polynomial
open scoped Polynomial

/-- The structural coefficient data required by the jet theorems. -/
structure CoefficientWord (D K : Type*) [CommRing D] [Field K] (p : ℕ) where
  red : D →+* K
  onto : Function.Surjective red
  kernel : ∀ x, red x = 0 → (2 : D) ∣ x
  truncates : (2 : D) ^ p = 0
  lastNonzero : (2 : D) ^ (p-1) ≠ 0

noncomputable def binaryReduction (p : ℕ) (hp : 0 < p) : ZMod (2^p) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self _ (Nat.ne_of_gt hp)) _

theorem binaryReduction_onto (p : ℕ) (hp : 0 < p) :
    Function.Surjective (binaryReduction p hp) := ZMod.castHom_surjective _

theorem binaryReduction_kernel (p : ℕ) (hp : 0 < p) (x : ZMod (2^p))
    (hx : binaryReduction p hp x = 0) : 2 ∣ x := by
  have hv : (x.val : ZMod 2) = 0 := by
    rw [← map_natCast (binaryReduction p hp) x.val, ZMod.natCast_zmod_val, hx]
  obtain ⟨z, hz⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hv
  exact ⟨(z : ZMod (2^p)), by rw [← ZMod.natCast_zmod_val x, hz, Nat.cast_mul, Nat.cast_ofNat]⟩

theorem binary_truncates (p : ℕ) : (2 : ZMod (2^p)) ^ p = 0 := by
  norm_cast
  exact ZMod.natCast_self _

theorem binary_last_nonzero (p : ℕ) (hp : 0 < p) : (2 : ZMod (2^p)) ^ (p-1) ≠ 0 := by
  intro hz
  have hcast : ((2^(p-1) : ℕ) : ZMod (2^p)) = 0 := by simpa using hz
  have hle := Nat.le_of_dvd (Nat.two_pow_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (show p-1<p by omega))) hle

noncomputable abbrev binaryWord (p : ℕ) (hp : 0 < p) : CoefficientWord (ZMod (2^p)) (ZMod 2) p :=
  ⟨binaryReduction p hp, binaryReduction_onto p hp, binaryReduction_kernel p hp,
    binary_truncates p, binary_last_nonzero p hp⟩

theorem adjoin_of_ne_zero {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (hd : 0 < f.natDegree) {x : R} (hx : x ≠ 0) :
    AdjoinRoot.of f x ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt hf (Polynomial.C_ne_zero.mpr hx) (by simpa using hd)

/-- Extending the residue field by an irreducible reduced polynomial
preserves both the full two-adic length and the exact coefficient kernel. -/
noncomputable def unramifiedWord {D K : Type*} [CommRing D] [Field K] {p : ℕ}
    (w : CoefficientWord D K p) (f : D[X]) (hf : f.Monic) [hi : Fact (Irreducible (f.map w.red))] :
    CoefficientWord (AdjoinRoot f) (AdjoinRoot (f.map w.red)) p where
  red := adjoinMap w.red f
  onto := adjoinMap_surjective _ w.onto _
  kernel := by
    intro x hx
    simpa only [map_ofNat] using adjoinMap_kernel 2 w.red w.onto w.kernel f x hx
  truncates := by
    simpa using congrArg (AdjoinRoot.of f) w.truncates
  lastNonzero := by
    have hdeg : 0 < f.natDegree := by simpa [hf.natDegree_map] using hi.out.natDegree_pos
    have h := adjoin_of_ne_zero hf hdeg w.lastNonzero
    simpa using h

theorem finite_monic_quotient {R : Type*} [CommRing R] [Finite R]
    {f : R[X]} (hf : f.Monic) : Finite (AdjoinRoot f) :=
  Finite.of_equiv (Fin f.natDegree → R) (AdjoinRoot.powerBasisAux' hf).equivFun.toEquiv.symm

theorem card_monic_quotient {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    Nat.card (AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hf).equivFun.toEquiv, Nat.card_fun]
  simp

theorem card_unramified (p : ℕ) (f : (ZMod (2^p))[X]) (hf : f.Monic) :
    Nat.card (AdjoinRoot f) = (2^f.natDegree)^p := by
  rw [card_monic_quotient hf, Nat.card_eq_fintype_card, ZMod.card, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem card_unramified_residue (p : ℕ) (hp : 0 < p) (f : (ZMod (2^p))[X]) (hf : f.Monic) :
    Nat.card (AdjoinRoot (f.map (binaryReduction p hp))) = 2^f.natDegree := by
  rw [card_monic_quotient (hf.map _), hf.natDegree_map, Nat.card_eq_fintype_card, ZMod.card]

#print axioms binaryReduction_onto
#print axioms binaryReduction_kernel
#print axioms binary_truncates
#print axioms binary_last_nonzero
#print axioms adjoin_of_ne_zero
#print axioms unramifiedWord
#print axioms finite_monic_quotient
#print axioms card_monic_quotient
#print axioms card_unramified
#print axioms card_unramified_residue

end Paper7.AlgebraCapacity
