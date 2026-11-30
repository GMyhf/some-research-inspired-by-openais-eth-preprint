import Paper7.FinitePrecisionSlotSharp

/-! Projection after recovering a slot tensor may expose repeated-slot
coefficients. This three-slot example also loses all partial-slot data
before the two numerical pins are inserted. -/

namespace Paper7.PartialSlots

open MvPolynomial Finset

variable {R:Type} [CommRing R]

noncomputable def repeated : MvPolynomial (Fin 3) R := X 0*X 1^2

noncomputable def repeatedExp : Fin 3→₀ℕ := Finsupp.single 0 1+Finsupp.single 1 2

theorem repeated_poly : (repeated:MvPolynomial (Fin 3) R)=monomial repeatedExp 1 := by
  rw [repeated,X_pow_eq_monomial,show (X (0:Fin 3):MvPolynomial (Fin 3) R)=monomial (Finsupp.single 0 1) 1 from rfl,
    monomial_mul,one_mul]
  rfl

theorem invisible (α:Fin 3→₀ℕ) (h:Partial id α) : coeff α (repeated:MvPolynomial (Fin 3) R)=0 := by
  have notEq:repeatedExp≠α := by
    intro eq
    have hh:=exponent_le id h 1
    rw [←eq] at hh
    norm_num [repeatedExp,Finsupp.single_apply] at hh
  simp [repeated_poly,coeff_monomial,notEq]

theorem pin_visible :
    eval₂Hom C (fun i:Fin 3=>if i=0 then X () else 1) (repeated:MvPolynomial (Fin 3) R)=X () := by
  simp [repeated]

#print axioms invisible
#print axioms pin_visible

end Paper7.PartialSlots
