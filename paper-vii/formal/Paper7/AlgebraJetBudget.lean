import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Option
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Whole-jet rank deficits charge determinant degree. The local determinant
divisibility holds over any commutative ring, including rings with zero divisors. -/

namespace Paper7.JetBudget

open Finset Polynomial
open scoped BigOperators Matrix Polynomial

variable {S : Type*} [CommRing S] {N r : ℕ}

/-- Each row chooses an error term or one of the `r` common rows. Distinct
nonerror choices are necessary for a nonzero determinant summand. -/
theorem det_factor_error (L : Matrix (Fin N) (Fin r) S) (U : Matrix (Fin r) (Fin N) S)
    (D : Matrix (Fin N) (Fin N) S) (z : S) : z^(N-r) ∣ (L*U + z • D).det := by
  classical
  let coeff (i : Fin N) : Option (Fin r) → S := fun j => j.elim z (fun k => L i k)
  let row (i : Fin N) : Option (Fin r) → Fin N → S := fun j => j.elim (D i) (fun k => U k)
  let term (i : Fin N) (j : Option (Fin r)) := coeff i j • row i j
  have rows : L*U + z • D = (fun i => ∑ j,term i j) := by
    ext i j
    simp [term,coeff,row,Fintype.sum_option,Finset.sum_apply,Matrix.mul_apply,smul_eq_mul,add_comm]
  have expand := Matrix.detRowAlternating.toMultilinearMap.map_sum term
  change Matrix.det (fun i => ∑ j,term i j) = ∑ f : Fin N → Option (Fin r), Matrix.det (fun i => term i (f i)) at expand
  rw [rows,expand]
  apply Finset.dvd_sum
  intro f _
  let S₀ := Finset.univ.filter (fun i => f i=none)
  let M : Matrix (Fin N) (Fin N) S := fun i => row i (f i)
  have factor : Matrix.det (fun i => term i (f i)) = (∏ i,coeff i (f i))*M.det :=
    Matrix.det_mul_column (fun i => coeff i (f i)) M
  rw [factor]
  by_cases dup : ∃ i j k, i≠j ∧ f i=some k ∧ f j=some k
  · obtain ⟨i,j,k,hij,hi,hj⟩ := dup
    have hz : M.det=0 := Matrix.det_zero_of_row_eq hij (by simp [M,row,hi,hj])
    simp [hz]
  · have hval (i : {i // f i≠none}) : (f i.val).isSome := Option.isSome_iff_ne_none.mpr i.2
    let g (i : {i // f i≠none}) : Fin r := (f i.val).get (hval i)
    have hi : Function.Injective g := by
      intro i j h
      apply Subtype.ext
      by_contra hne
      apply dup
      refine ⟨i.1,j.1,g i,hne,(Option.some_get _).symm,?_⟩
      rw [h]; exact (Option.some_get _).symm
    have hc := Fintype.card_le_of_injective g hi
    have hcard : N-r≤S₀.card := by
      have hh := Fintype.card_subtype_compl (fun i : Fin N => f i=none)
      simp only [Fintype.card_fin] at hc hh
      rw [Fintype.card_subtype (fun i : Fin N => f i=none)] at hh
      change Fintype.card {i // f i≠none}=N-S₀.card at hh
      omega
    let v (i : Fin N) : S := (f i).elim 1 (fun k => L i k)
    have prod : (∏ i,coeff i (f i)) = z^S₀.card * ∏ i,v i := by
      have val (i : Fin N) : coeff i (f i) = (if f i=none then z else 1)*v i := by
        cases hh : f i <;> simp [coeff,v,hh]
      simp_rw [val]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp [Finset.prod_ite,S₀]
    rw [prod]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow z hcard) _) _

/-- A factorization over the actual quotient ring suffices. The factor matrices
are lifted entry by entry, and every discrepancy is a multiple of `z`. -/
theorem quotient_factor_dvd (M : Matrix (Fin N) (Fin N) S) (z : S)
    (L : Matrix (Fin N) (Fin r) (S ⧸ Ideal.span {z}))
    (U : Matrix (Fin r) (Fin N) (S ⧸ Ideal.span {z}))
    (he : (Ideal.Quotient.mk (Ideal.span {z})).mapMatrix M=L*U) : z^(N-r) ∣ M.det := by
  classical
  let φ := Ideal.Quotient.mk (Ideal.span {z})
  choose A₀ hA using (fun i j => Ideal.Quotient.mk_surjective (L i j))
  choose B₀ hB using (fun i j => Ideal.Quotient.mk_surjective (U i j))
  let A : Matrix (Fin N) (Fin r) S := A₀
  let B : Matrix (Fin r) (Fin N) S := B₀
  have hA' : A.map φ=L := by ext i j; exact hA i j
  have hB' : B.map φ=U := by ext i j; exact hB i j
  have hdiff : φ.mapMatrix (M-A*B)=0 := by
    rw [map_sub]
    change φ.mapMatrix M-(A*B).map φ=0
    rw [Matrix.map_mul, hA',hB']; exact sub_eq_zero.mpr he
  have hd (i j : Fin N) : z ∣ M i j-(A*B) i j := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrFun (congrFun hdiff i) j
  choose D₀ hD using hd
  let D : Matrix (Fin N) (Fin N) S := D₀
  have hm : M=A*B+z • D := by ext i j; exact (sub_eq_iff_eq_add.mp (hD i j)).trans (add_comm _ _)
  rw [hm]; exact det_factor_error A B D z

variable {F : Type*} [Field F]

/-- Leibniz' formula bounds determinant degree for arbitrary entries and cancellations. -/
theorem degree_ceiling (M : Matrix (Fin N) (Fin N) F[X]) (d : ℕ)
    (hd : ∀i j,(M i j).natDegree≤d) : M.det.natDegree≤N*d := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le; intro σ _
  apply (Polynomial.natDegree_smul_le (Equiv.Perm.sign σ) _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hd (σ i) i)

/-- (RB) with actual inner rank bounds over each independent local jet ring.
Distinct evaluation sites charge disjoint polynomial root multiplicities. -/
theorem jet_determinant_budget {I : Type*} [Fintype I]
    (M : Matrix (Fin N) (Fin N) F[X]) (a : I → F) (k r : I → ℕ) (ha : Function.Injective a)
    (hM : M.det≠0) (d : ℕ) (hd : ∀i j,(M i j).natDegree≤d)
    (jets : ∀ t, let z : F[X] := (X-C (a t))^(k t)
      ∃ (L : Matrix (Fin N) (Fin (r t)) (F[X] ⧸ Ideal.span {z}))
        (U : Matrix (Fin (r t)) (Fin N) (F[X] ⧸ Ideal.span {z})),
        (Ideal.Quotient.mk (Ideal.span {z})).mapMatrix M=L*U) :
    (∑ t,k t*(N-r t)) ≤ M.det.natDegree ∧ M.det.natDegree ≤ N*d := by
  classical
  refine ⟨?_,degree_ceiling M d hd⟩
  have each (t : I) : k t*(N-r t) ≤ rootMultiplicity (a t) M.det := by
    obtain ⟨L,U,h⟩ := jets t
    apply (Polynomial.le_rootMultiplicity_iff hM).mpr
    rw [pow_mul]
    exact quotient_factor_dvd M _ L U h
  let A := Finset.univ.image a
  have counts : ∑ t,rootMultiplicity (a t) M.det = ∑ v ∈ A,M.det.roots.count v := by
    rw [show A=Finset.univ.image a from rfl,Finset.sum_image (fun _ _ _ _ h => ha h)]
    simp only [Polynomial.count_roots]
  calc
    _ ≤ ∑ t,rootMultiplicity (a t) M.det := Finset.sum_le_sum (fun t _ => each t)
    _ = ∑ v ∈ A,M.det.roots.count v := counts
    _ ≤ ∑ v ∈ A∪M.det.roots.toFinset,M.det.roots.count v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
    _ = M.det.roots.card := Multiset.sum_count_eq_card (fun a ha =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := Polynomial.card_roots' _

#print axioms det_factor_error
#print axioms quotient_factor_dvd
#print axioms degree_ceiling
#print axioms jet_determinant_budget

end Paper7.JetBudget
