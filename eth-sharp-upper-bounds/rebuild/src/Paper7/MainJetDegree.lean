import Paper7.MainDifferences
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions

/-! In MAIN's correction substitution each independent Boolean indeterminate
enters multiplied by the jet variable. This filtration survives the actual
incidence-polynomial evaluator, even over a ring with nilpotents. -/

namespace Paper7.MainJets

open scoped BigOperators Polynomial
open Polynomial
variable {V I R : Type} [CommRing R]

abbrev Nested (V R : Type) [CommRing R] := Polynomial (MvPolynomial V R)

def Filtered (p : Nested V R) := ∀ j, (p.coeff j).totalDegree≤j

theorem filtered_add {p q : Nested V R} (hp : Filtered p) (hq : Filtered q) : Filtered (p+q) := by
  intro j
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp j) (hq j))

theorem filtered_mul {p q : Nested V R} (hp : Filtered p) (hq : Filtered q) : Filtered (p*q) := by
  intro j
  rw [coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  have eq := Finset.mem_antidiagonal.mp ha
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (hp a.1) (hq a.2)).trans_eq eq)

theorem filtered_lift (p : R[X]) : Filtered (p.map (MvPolynomial.C : R→+*MvPolynomial V R)) := by
  intro j
  simp [coeff_map]

theorem filtered_const (a : R) : Filtered (C (MvPolynomial.C a : MvPolynomial V R)) := by
  simpa using filtered_lift (V := V) (C a)

theorem filtered_ZX (v : V) : Filtered (monomial 1 (MvPolynomial.X v : MvPolynomial V R)) := by
  intro j
  by_cases hj : j=1
  · subst j
    rw [coeff_monomial]
    simp only [if_true]
    cases subsingleton_or_nontrivial R with
    | inl h =>
      have eq : (MvPolynomial.X v : MvPolynomial V R)=0 := Subsingleton.elim _ _
      simp [eq]
    | inr _ => exact (MvPolynomial.totalDegree_X v).le
  · simp [coeff_monomial,Ne.symm hj]

theorem filtered_sum {α : Type} (s : Finset α) (f : α→Nested V R) (h : ∀j∈s, Filtered (f j)) :
    Filtered (∑ j∈s, f j) := by
  intro k
  rw [finset_sum_coeff]
  exact MvPolynomial.totalDegree_finsetSum_le (fun j hj => h j hj k)

noncomputable def constantMap : R→+*Nested V R := Polynomial.C.comp MvPolynomial.C

theorem filtered_eval (Φ : MvPolynomial I R) (r : I→Nested V R) (hr : ∀ i, Filtered (r i)) :
    Filtered (MvPolynomial.eval₂Hom constantMap r Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C]; exact filtered_const a
  | add p q hp hq => rw [map_add]; exact filtered_add hp hq
  | mul_X p i hp => rw [map_mul,MvPolynomial.eval₂Hom_X']; exact filtered_mul hp (hr i)

variable [Fintype V] [DecidableEq V]

/-- The constant evaluation is taken on the actual assignment A. The variable
part uses the whole first-divided Taylor correction of each physical row. -/
noncomputable def argument (row : V→R[X]) (t : R) (A : Finset V) : Nested V R :=
  C (MvPolynomial.C (∑ v∈A, (row v).eval t)) +
    ∑ v, ((taylor t (row v)).divX.map MvPolynomial.C) * monomial 1 (MvPolynomial.X v)

omit [DecidableEq V] in
theorem argument_filtered (row : V→R[X]) (t : R) (A : Finset V) : Filtered (argument row t A) :=
  filtered_add (filtered_const _) (filtered_sum _ _ (fun v _ => filtered_mul (filtered_lift _) (filtered_ZX v)))

noncomputable def evaluateAux (B : Finset V) : Nested V R→+*R[X] :=
  Polynomial.mapRingHom (MvPolynomial.eval (MainDifferences.point B))

theorem evaluate_argument (row : V→R[X]) (t : R) (A B : Finset V) :
    evaluateAux B (argument row t A) =
      C (∑ v∈A, (row v).eval t) + ∑ v∈B, (taylor t (row v)).divX * X := by
  have hc : (MvPolynomial.eval (MainDifferences.point B : V→R)).comp MvPolynomial.C = RingHom.id R := by ext; simp
  unfold argument
  rw [map_add]
  congr 1
  · simp [evaluateAux]
  · calc
      _ = ∑ v : V, if v∈B then (taylor t (row v)).divX*X else 0 := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v∈B <;> simp [evaluateAux,Polynomial.map_mul,Polynomial.map_map,MainDifferences.point,hv,monomial_one_right_eq_X_pow,hc]
      _ = _ := by simp

theorem argument_diagonal (row : V→R[X]) (t : R) (A : Finset V) :
    evaluateAux A (argument row t A) = taylor t (∑ v∈A, row v) := by
  rw [evaluate_argument,map_sum,map_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have eq : (taylor t (row v)).coeff 0 = (row v).eval t := by
    rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add]
  rw [← eq,add_comm,divX_mul_X_add]

end Paper7.MainJets

#print axioms Paper7.MainJets.filtered_eval
#print axioms Paper7.MainJets.argument_filtered
#print axioms Paper7.MainJets.argument_diagonal
