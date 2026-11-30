import Paper7.MainDifferences
import VariableEntry

/-!
# Contracting compact incidence monomials counts exactly once

We use the CP74 generic Boolean difference identity over the actual
coefficient ring (including finite Jet rings). Distinct incidence copies
are identified only at evaluation; the weight is computed from their
projected support, not their cardinality.
-/
namespace SharpETH.Compact
open scoped BigOperators
open Paper7.MainDifferences

variable {V I R : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] [CommRing R]

def incidencePoint (var : I → V) (A : Finset V) : Finset I :=
  Finset.univ.filter (fun i => var i ∈ A)

omit [Fintype V] [DecidableEq I] in
theorem support_iff_projected (var : I → V) (S : Finset I) (A : Finset V) :
    S ⊆ incidencePoint var A ↔ S.image var ⊆ A := by
  rw [Finset.image_subset_iff]
  simp [incidencePoint,Finset.subset_iff]

/-- Exact total-degree cap is part of the theorem; no truncation based on
each test separately is used. -/
theorem sparse_support_sum (var : I → V) (p : MvPolynomial I R) (K : ℕ)
    (hdeg : p.totalDegree ≤ K) :
    (∑ A ∈ (Finset.univ : Finset V).powerset,
      MvPolynomial.eval (point (incidencePoint var A)) p) =
    ∑ S ∈ (Finset.univ : Finset I).powerset.filter (fun t => t.card ≤ K),
      diff S (fun U => MvPolynomial.eval (point U) p) *
        (2:R)^(Fintype.card V-(S.image var).card) := by
  let T := (Finset.univ : Finset I).powerset.filter (fun t => t.card ≤ K)
  have ht (A : Finset V) :
      (incidencePoint var A).powerset.filter (fun t => t.card ≤ K) =
        T.filter (fun t => t.image var ⊆ A) := by
    ext S
    simp [T,support_iff_projected, and_comm]
  have hc (S : Finset I) :
      (∑ A ∈ (Finset.univ : Finset V).powerset, if S.image var ⊆ A then (1:R) else 0)
        = (2:R)^(Fintype.card V-(S.image var).card) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_one]
    rw [supersets_card _ _ (Finset.subset_univ _),Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = ∑ A ∈ (Finset.univ : Finset V).powerset, ∑ S ∈ T,
        if S.image var ⊆ A then diff S (fun U => MvPolynomial.eval (point U) p) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [reconstruct (incidencePoint var A) p K hdeg, ht, Finset.sum_filter]
    _ = ∑ S ∈ T, ∑ A ∈ (Finset.univ : Finset V).powerset,
        if S.image var ⊆ A then diff S (fun U => MvPolynomial.eval (point U) p) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [←hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : S.image var ⊆ A <;> simp [h]

#print axioms support_iff_projected
#print axioms sparse_support_sum
end SharpETH.Compact

