import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.Ring

/-! A deliberately narrow formal obstruction.  A semantic Boolean algebra has
nontrivial idempotents.  It cannot embed by a ring homomorphism into an integral
domain.  In particular a quotient map from a formal polynomial domain to that
semantic algebra cannot have a ring-homomorphic section.  This file does not
formalize the source algorithm, circuit lower bounds, or complexity classes. -/

namespace NativeComplexity.NormalForm

theorem idempotent_zero_or_one {B : Type*} [CommRing B] [IsDomain B]
    (b : B) (hb : b * b = b) : b = 0 ∨ b = 1 := by
  have hz : b * (b - 1) = 0 := by
    calc
      b * (b - 1) = b * b - b := by ring
      _ = 0 := by rw [hb, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem nontrivial_idempotent_forbids_injective_hom
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (e : A) (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (f : A →+* B) : ¬ Function.Injective f := by
  intro hf
  have he' : f e * f e = f e := by rw [← map_mul, he]
  rcases idempotent_zero_or_one (f e) he' with h | h
  · exact h0 (hf (by simpa using h))
  · exact h1 (hf (by simpa using h))

theorem nontrivial_idempotent_forbids_section
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (e : A) (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (q : B →+* A) (liftMap : A →+* B) :
    ¬ Function.LeftInverse q liftMap := by
  intro hs
  exact nontrivial_idempotent_forbids_injective_hom e he h0 h1 liftMap hs.injective

theorem product_has_no_domain_section
    {R B : Type*} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B]
    (q : B →+* R × R) (liftMap : R × R →+* B) :
    ¬ Function.LeftInverse q liftMap := by
  have h0 : ((1, 0) : R × R) ≠ (0 : R × R) := by
    intro h
    have : (1 : R) = 0 := congrArg Prod.fst h
    exact one_ne_zero this
  have h1 : ((1, 0) : R × R) ≠ (1 : R × R) := by
    intro h
    have : (0 : R) = 1 := congrArg Prod.snd h
    exact zero_ne_one this
  exact nontrivial_idempotent_forbids_section ((1, 0) : R × R)
    (by ext <;> simp) h0 h1 q liftMap

#print axioms idempotent_zero_or_one
#print axioms nontrivial_idempotent_forbids_injective_hom
#print axioms nontrivial_idempotent_forbids_section
#print axioms product_has_no_domain_section

end NativeComplexity.NormalForm
