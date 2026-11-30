import Paper7.HamiltonianPolynomial
import Paper7.BooleanJoint

namespace Paper7.HamiltonianMultilinear

open MvPolynomial
open scoped BigOperators Classical

variable {N : ℕ} {R : Type} [CommRing R]

theorem term_degree (f : Fin N → Fin N) (e : Fin N×Fin N) :
    (∏ v : Fin N,(X (v,f v) : MvPolynomial (Fin N×Fin N) R)).degreeOf e≤1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    rw [Subsingleton.elim (∏ v : Fin N,(X (v,f v) : MvPolynomial (Fin N×Fin N) R)) 0]
    simp
  letI := hR
  apply (degreeOf_prod_le e Finset.univ _).trans
  calc
    _≤∑ v : Fin N, if v=e.1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases h : v=e.1
      · simp only [if_pos h,degreeOf_X]
        split_ifs <;> omega
      · have hh : (v,f v)≠e := fun hh => h (congrArg Prod.fst hh)
        simp [degreeOf_X,Ne.symm hh,h]
    _=1 := by simp

theorem sum_degree {A : Type} [Fintype A] (f : A → Fin N → Fin N) (e : Fin N×Fin N) :
    (∑ a : A,∏ v : Fin N,(X (v,f a v) : MvPolynomial (Fin N×Fin N) R)).degreeOf e≤1 :=
  (degreeOf_sum_le e Finset.univ _).trans (Finset.sup_le (fun a _ => term_degree (f a) e))

theorem degree (G : Fin N → Fin N → Bool) (e : Fin N×Fin N) :
    (HamiltonianPolynomial.polynomial G (X : Fin N×Fin N → MvPolynomial (Fin N×Fin N) R)).degreeOf e≤1 :=
  sum_degree (fun f : HamiltonianPolynomial.Supported G => f.val.val) e

theorem fixed (G : Fin N → Fin N → Bool) :
    BooleanMultilinear.linearize
      (HamiltonianPolynomial.polynomial G (X : Fin N×Fin N → MvPolynomial (Fin N×Fin N) R))=
      HamiltonianPolynomial.polynomial G (X : Fin N×Fin N → MvPolynomial (Fin N×Fin N) R) :=
  BooleanMultilinear.fixed _ (degree G)

#print axioms degree
#print axioms fixed

end Paper7.HamiltonianMultilinear
