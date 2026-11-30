import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Universal-ring semantics for coefficient-natural scalar operations.
This formalizes a semantic criterion, not a circuit-size assertion.+-/

universe u

namespace NativeSemantics

open MvPolynomial

variable (R σ : Type u) [CommRing R]

abbrev ScalarFamily :=
  ∀ (A : Type u) [CommRing A], (R →+* A) → (σ → A) → A

def IsNatural (op : ScalarFamily R σ) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B]
    (c : R →+* A) (φ : A →+* B) (x : σ → A),
    φ (op A c x) = op B (φ.comp c) (fun i => φ (x i))

noncomputable def universalPolynomial (op : ScalarFamily R σ) : MvPolynomial σ R :=
  op (MvPolynomial σ R) C X

theorem natural_is_polynomial (op : ScalarFamily R σ) (h : IsNatural R σ op)
    (A : Type u) [CommRing A] (c : R →+* A) (x : σ → A) :
    op A c x = eval₂Hom c x (universalPolynomial R σ op) := by
  have hc : (eval₂Hom c x).comp (C : R →+* MvPolynomial σ R) = c := by
    ext r
    simp
  have hx : (fun i => eval₂Hom c x (X i)) = x := by
    funext i
    simp
  have hh := h (MvPolynomial σ R) A C (eval₂Hom c x) X
  rw [hc, hx] at hh
  exact hh.symm

theorem polynomial_is_natural (P : MvPolynomial σ R) :
    IsNatural R σ (fun _ _ c x => eval₂Hom c x P) := by
  intro A B _ _ c φ x
  exact map_eval₂Hom c x φ P

theorem universal_polynomial_unique (op : ScalarFamily R σ)
    (P : MvPolynomial σ R)
    (hp : ∀ (A : Type u) [CommRing A] (c : R →+* A) (x : σ → A),
      op A c x = eval₂Hom c x P) :
    universalPolynomial R σ op = P := by
  simpa [universalPolynomial] using hp (MvPolynomial σ R) C X

abbrev ControlFamily (I : Type u) :=
  ∀ (A : Type u) [CommRing A], (R →+* A) → (σ → A) → I

def IsNaturalControl {I : Type u} (select : ControlFamily R σ I) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B]
    (c : R →+* A) (φ : A →+* B) (x : σ → A),
    select A c x = select B (φ.comp c) (fun i => φ (x i))

/-- A selector into a fixed control type that commutes with every base change
cannot inspect input values. The universe contains the polynomial algebra. -/
theorem natural_control_constant {I : Type u} (select : ControlFamily R σ I)
    (h : IsNaturalControl R σ select)
    (A : Type u) [CommRing A] (c : R →+* A) (x : σ → A) :
    select A c x = select (MvPolynomial σ R) C X := by
  have hc : (eval₂Hom c x).comp (C : R →+* MvPolynomial σ R) = c := by
    ext r
    simp
  have hx : (fun i => eval₂Hom c x (X i)) = x := by
    funext i
    simp
  have hh := h (MvPolynomial σ R) A C (eval₂Hom c x) X
  rw [hc, hx] at hh
  exact hh.symm

end NativeSemantics

#print axioms NativeSemantics.natural_is_polynomial
#print axioms NativeSemantics.polynomial_is_natural
#print axioms NativeSemantics.universal_polynomial_unique
#print axioms NativeSemantics.natural_control_constant
