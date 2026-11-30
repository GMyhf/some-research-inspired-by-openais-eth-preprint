import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Natural scalar operations on the precise unit locus of a fixed
polynomial are exactly elements of its actual localization. This semantic
representation makes no uncharged claim about arithmetic circuit size. -/

universe u

namespace Paper7.LocalizedSemantics

open MvPolynomial

variable {R I : Type u} [CommRing R] (g : MvPolynomial I R)

abbrev Universal := Localization.Away g

noncomputable def polyMap : MvPolynomial I R →+* Universal g := algebraMap _ _
noncomputable def coeffMap : R →+* Universal g := (polyMap g).comp C
noncomputable def tuple : I → Universal g := fun i => polyMap g (X i)

theorem universal_evaluation : eval₂Hom (coeffMap g) (tuple g)=polyMap g := by
  ext <;> simp [coeffMap,tuple]

theorem universal_unit : IsUnit (eval₂Hom (coeffMap g) (tuple g) g) := by
  rw [universal_evaluation]
  exact IsLocalization.Away.algebraMap_isUnit g

noncomputable def evaluate {A : Type u} [CommRing A] (c : R →+* A) (x : I → A)
    (hx : IsUnit (eval₂Hom c x g)) : Universal g →+* A :=
  IsLocalization.Away.lift g hx

theorem evaluate_poly {A : Type u} [CommRing A] (c : R →+* A) (x : I → A)
    (hx : IsUnit (eval₂Hom c x g)) (P : MvPolynomial I R) :
    evaluate g c x hx (polyMap g P)=eval₂Hom c x P :=
  IsLocalization.Away.lift_eq g hx P

theorem evaluate_coeff {A : Type u} [CommRing A] (c : R →+* A) (x : I → A)
    (hx : IsUnit (eval₂Hom c x g)) : (evaluate g c x hx).comp (coeffMap g)=c := by
  ext r
  exact (evaluate_poly g c x hx (C r)).trans (by simp)

theorem evaluate_tuple {A : Type u} [CommRing A] (c : R →+* A) (x : I → A)
    (hx : IsUnit (eval₂Hom c x g)) : (fun i => evaluate g c x hx (tuple g i))=x := by
  funext i
  exact (evaluate_poly g c x hx (X i)).trans (by simp)

theorem map_unit {A B : Type u} [CommRing A] [CommRing B]
    (c : R →+* A) (φ : A →+* B) (x : I → A) (hx : IsUnit (eval₂Hom c x g)) :
    IsUnit (eval₂Hom (φ.comp c) (fun i => φ (x i)) g) := by
  rw [← map_eval₂Hom c x φ g]
  exact hx.map φ

theorem evaluate_map {A B : Type u} [CommRing A] [CommRing B]
    (c : R →+* A) (φ : A →+* B) (x : I → A) (hx : IsUnit (eval₂Hom c x g)) :
    φ.comp (evaluate g c x hx)=
      evaluate g (φ.comp c) (fun i => φ (x i)) (map_unit g c φ x hx) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  apply RingHom.ext
  intro P
  change φ (evaluate g c x hx (polyMap g P))=
    evaluate g (φ.comp c) (fun i => φ (x i)) (map_unit g c φ x hx) (polyMap g P)
  rw [evaluate_poly,evaluate_poly]
  exact map_eval₂Hom c x φ P

theorem evaluate_universal : evaluate g (coeffMap g) (tuple g) (universal_unit g)=RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  apply RingHom.ext
  intro P
  change evaluate g (coeffMap g) (tuple g) (universal_unit g) (polyMap g P)=polyMap g P
  rw [evaluate_poly,universal_evaluation]

abbrev Family := ∀ (A : Type u) [CommRing A] (c : R →+* A) (x : I → A),
  IsUnit (eval₂Hom c x g) → A

def IsNatural (op : Family g) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B]
    (c : R →+* A) (φ : A →+* B) (x : I → A) (hx : IsUnit (eval₂Hom c x g)),
    φ (op A c x hx)=op B (φ.comp c) (fun i => φ (x i)) (map_unit g c φ x hx)

noncomputable def representative (op : Family g) : Universal g :=
  op (Universal g) (coeffMap g) (tuple g) (universal_unit g)

theorem natural_representation (op : Family g) (hn : IsNatural g op)
    (A : Type u) [CommRing A] (c : R →+* A) (x : I → A)
    (hx : IsUnit (eval₂Hom c x g)) :
    op A c x hx=evaluate g c x hx (representative g op) := by
  have h := hn (Universal g) A (coeffMap g) (evaluate g c x hx) (tuple g) (universal_unit g)
  simpa only [evaluate_coeff,evaluate_tuple] using h.symm

noncomputable def representedFamily (z : Universal g) : Family g :=
  fun _ _ c x hx => evaluate g c x hx z

theorem represented_natural (z : Universal g) : IsNatural g (representedFamily g z) := by
  intro A B _ _ c φ x hx
  exact congrArg (fun f : Universal g →+* B => f z) (evaluate_map g c φ x hx)

theorem representation_unique (op : Family g) (z : Universal g)
    (hz : ∀ (A : Type u) [CommRing A] (c : R →+* A) (x : I → A)
      (hx : IsUnit (eval₂Hom c x g)), op A c x hx=evaluate g c x hx z) :
    representative g op=z := by
  have h := hz (Universal g) (coeffMap g) (tuple g) (universal_unit g)
  rw [evaluate_universal] at h
  exact h

theorem natural_iff (op : Family g) : IsNatural g op ↔
    ∃! z : Universal g, ∀ (A : Type u) [CommRing A] (c : R →+* A) (x : I → A)
      (hx : IsUnit (eval₂Hom c x g)), op A c x hx=evaluate g c x hx z := by
  constructor
  · intro hn
    exact ⟨representative g op,natural_representation g op hn,
      fun z hz => (representation_unique g op z hz).symm⟩
  · rintro ⟨z,hz,_⟩
    intro A B _ _ c φ x hx
    rw [hz,hz]
    exact congrArg (fun f : Universal g →+* B => f z) (evaluate_map g c φ x hx)

#print axioms evaluate_map
#print axioms natural_representation
#print axioms represented_natural
#print axioms representation_unique
#print axioms natural_iff

end Paper7.LocalizedSemantics
