import Paper7.WalkCircuit
import Paper7.WalkMarkers
import Paper7.HamiltonianPolynomial

/-! Rooted closed walks select Hamiltonian cycles with coefficient one
over arbitrary commutative coefficient rings. -/

namespace Paper7.WalkHamiltonian

open RootedWalk WalkPaths MvPolynomial
open scoped BigOperators Classical

noncomputable local instance finDecidable (k : ℕ) : DecidableEq (Fin k) :=
  fun _ _ => Classical.propDecidable _

variable {n : ℕ} (root : Fin (n+1))

abbrev Arrivals := {p : Fin (n+1) → Fin (n+1) // endpoint root p=root ∧ Function.Surjective p}

theorem previous_zero : (finRotate (n+1)).symm 0=Fin.last n := by
  apply (finRotate (n+1)).injective
  rw [Equiv.apply_symm_apply,finRotate_last]

noncomputable def traversal : Arrivals root ≃ Orders root where
  toFun p := ⟨(finRotate (n+1)).symm.trans
    (Equiv.ofBijective p.val ⟨(Finite.injective_iff_surjective).mpr p.property.2,p.property.2⟩),by
    change p.val ((finRotate (n+1)).symm 0)=root
    rw [previous_zero]
    exact p.property.1⟩
  invFun e := ⟨fun i => e.val (finRotate (n+1) i),by
    constructor
    · change e.val (finRotate (n+1) (Fin.last n))=root
      rw [finRotate_last]
      exact e.property
    · exact e.val.surjective.comp (finRotate (n+1)).surjective⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    exact congrArg p.val ((finRotate (n+1)).symm_apply_apply i)
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrArg e.val ((finRotate (n+1)).apply_symm_apply i)

variable {R : Type} [CommRing R]

theorem order_weight (A : Fin (n+1) → Fin (n+1) → R) (e : Orders root) :
    weight A root (fun i => e.val (finRotate (n+1) i))=
      ∏ i, A (e.val i) (e.val (finRotate (n+1) i)) := by
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (fun v => A v (e.val (finRotate (n+1) i)))
  refine Fin.cases ?_ (fun j => ?_) i
  · exact e.property.symm
  · change e.val (finRotate (n+1) j.castSucc)=e.val j.succ
    exact congrArg e.val (finRotate_of_lt j.isLt)

theorem arrival_sum (A : Fin (n+1) → Fin (n+1) → R) :
    (∑ p : Arrivals root,weight A root p.val)=
      ∑ f : Cycles (n:=n), ∏ v,A v (f.val v) := by
  rw [← Equiv.sum_comp (traversal root).symm (fun p => weight A root p.val)]
  simp_rw [show ∀ e : Orders root,weight A root ((traversal root).symm e).val=
    ∏ v,A v ((cycleEquiv root e).val v) from fun e =>
      (order_weight root A e).trans (edge_product root (fun ij => A ij.1 ij.2) e)]
  exact Equiv.sum_comp (cycleEquiv root) (fun f => ∏ v,A v (f.val v))

theorem marked_weight {k : ℕ} (A : Fin (n+1) → Fin (n+1) → R) (p : Fin k → Fin (n+1)) :
    weight (fun i j => C (A i j)*X j) root p=
      C (weight A root p)*∏ i, (X (p i) : MvPolynomial (Fin (n+1)) R) := by
  simp only [weight,Finset.prod_mul_distrib,← map_prod]

noncomputable def polynomial (A : Fin (n+1) → Fin (n+1) → R) : MvPolynomial (Fin (n+1)) R :=
  row (fun i j => C (A i j)*X j) root (n+1) root

theorem full_marker (A : Fin (n+1) → Fin (n+1) → R) :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize (polynomial root A))=
      ∑ f : Cycles (n:=n), ∏ v,A v (f.val v) := by
  rw [polynomial,paths,BooleanMultilinear.linearize_sum,coeff_sum]
  have ht (p : Fin (n+1) → Fin (n+1)) :
      coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize
        (if endpoint root p=root then weight (fun i j => C (A i j)*X j) root p else 0))=
      if endpoint root p=root ∧ Function.Surjective p then weight A root p else 0 := by
    by_cases h : endpoint root p=root
    · rw [if_pos h,marked_weight]
      simpa only [h,true_and] using WalkMarkers.top_arrivals p (weight A root p)
    · simp [h,BooleanMultilinear.linearize]
  calc
    _=∑ p : Fin (n+1) → Fin (n+1),
        if endpoint root p=root ∧ Function.Surjective p then weight A root p else 0 := by
      apply Finset.sum_congr
      · ext p; simp
      · intro p _; exact ht p
    _=∑ p : Arrivals root,weight A root p.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _=_ := arrival_sum root A

#print axioms traversal
#print axioms order_weight
#print axioms arrival_sum
#print axioms full_marker

end Paper7.WalkHamiltonian
