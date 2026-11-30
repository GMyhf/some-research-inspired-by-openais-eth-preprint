import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! GB6. The polynomial of a concrete support uses its actual indices
and has a nonvanishing monomial for every support member. -/
noncomputable section
namespace Paper7.GlobalParityWitnessPolynomial
open Finset Polynomial
open scoped Classical BigOperators
variable {K:Type*} [Field K] {M:ℕ}
def characteristic (S:Finset (Fin M)):Polynomial K:=∑x∈S,monomial x.val 1
theorem coefficient (S:Finset (Fin M)) (i:Fin M):
    (characteristic (K:=K) S).coeff i.val=if i∈S then 1 else 0:=by
  simp only [characteristic,Polynomial.finset_sum_coeff,coeff_monomial,Fin.val_inj,Finset.sum_ite_eq']
theorem nonzero_ {S:Finset (Fin M)} (h:S.Nonempty):characteristic (K:=K) S≠0:=by
  obtain ⟨i,hi⟩:=h;intro e
  have q:=congrArg (fun p:Polynomial K=>p.coeff i.val) e
  simp [coefficient,hi] at q
theorem evaluate (S:Finset (Fin M)) (z:K):
    (characteristic S).eval z=∑i∈S,z^i.val:=by simp [characteristic,Polynomial.eval_finset_sum,eval_monomial]
theorem degree_ (S:Finset (Fin M)):(characteristic (K:=K) S).natDegree≤M-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x _;exact (Polynomial.natDegree_monomial_le _).trans (by have:=x.isLt;omega)
def zeros [Fintype K] (S:Finset (Fin M)):Finset K:=univ.filter (fun z=>(characteristic S).eval z=0)
theorem roots_bound [Fintype K] {S:Finset (Fin M)} (h:S.Nonempty):(zeros (K:=K) S).card≤M-1:=by
  apply le_trans _ (degree_ (K:=K) S)
  apply Polynomial.card_le_degree_of_subset_roots;intro z hz
  exact (Polynomial.mem_roots (nonzero_ h)).mpr (mem_filter.mp hz).2

#print axioms roots_bound
end Paper7.GlobalParityWitnessPolynomial
end
