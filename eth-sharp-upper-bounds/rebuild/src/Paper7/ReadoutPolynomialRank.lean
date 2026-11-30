import Paper7.ReadoutSwitches
import Paper7.CapacityPatterns
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Polynomial postprocessing of a width-r separated scalar uses at
most (r+d choose d) separated monomials. The construction takes the
actual polynomial, grouped by its distinct exponent vectors. -/

noncomputable section
namespace Paper7.ReadoutSwitches
open scoped BigOperators
open CapacityPatterns

def lifted (r:ℕ) (P:Polynomial ℝ) : MvPolynomial (Fin r) ℝ :=
  P.eval₂ MvPolynomial.C (∑i:Fin r,MvPolynomial.X i)

theorem lifted_degree (r:ℕ) (P:Polynomial ℝ) : (lifted r P).totalDegree≤P.natDegree := by
  rw [lifted,Polynomial.eval₂_eq_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  have one : (∑i:Fin r,(MvPolynomial.X i:MvPolynomial (Fin r) ℝ)).totalDegree≤1 :=
    MvPolynomial.totalDegree_finsetSum_le (fun i _ => (MvPolynomial.totalDegree_X i).le)
  have pow := MvPolynomial.totalDegree_pow (∑i:Fin r,(MvPolynomial.X i:MvPolynomial (Fin r) ℝ)) n
  apply (MvPolynomial.totalDegree_mul ..).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  exact pow.trans ((by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n one : _≤n).trans
    (Polynomial.le_natDegree_of_mem_supp _ hn))

theorem lifted_eval (r:ℕ) (P:Polynomial ℝ) (t:Fin r→ℝ) :
    MvPolynomial.eval t (lifted r P)=P.eval (∑i,t i) := by
  simp only [lifted,Polynomial.eval₂_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,
    MvPolynomial.eval_C,MvPolynomial.eval_X]

theorem dimension (r d:ℕ) (Q:MvPolynomial (Fin r) ℝ) (bound:Q.totalDegree≤d) :
    Q.support.card≤(r+d).choose d := by
  let place (s:Q.support) : Sym (Option (Fin r)) d :=
    padExponents ⟨s.val,(MvPolynomial.le_totalDegree s.property).trans bound⟩
  have inj : Function.Injective place := fun a b h => Subtype.ext (congrArg (fun t:BoundedExponents (Fin r) d => t.val) (padExponents_injective h))
  have xs := Fintype.card_le_of_injective _ inj
  simpa [Sym.card_sym_eq_choose] using xs

def mono {I:Type*} [Fintype I] (a:I→₀ℕ) (v:I→ℝ) := ∏i,v i^(a i)

theorem split_polynomial {A C:Type*} {r d:ℕ} (L:A→Fin r→ℝ) (R:C→Fin r→ℝ) (P:Polynomial ℝ)
    (degree:P.natDegree≤d) :
    ∃n≤(r+d).choose d,∃L':A→Fin n→ℝ,∃R':C→Fin n→ℝ,
      ∀a c,P.eval (∑j,L a j*R c j)=∑j,L' a j*R' c j := by
  let Q := lifted r P
  let order := (Fintype.equivFin Q.support).symm
  refine ⟨Fintype.card Q.support,by simpa using dimension r d Q ((lifted_degree r P).trans degree),?_,?_,?_⟩
  · exact fun a j => MvPolynomial.coeff (order j).val Q*mono (order j).val (L a)
  · exact fun c j => mono (order j).val (R c)
  · intro a c
    rw [←lifted_eval r P (fun j => L a j*R c j)]
    change MvPolynomial.eval _ Q=_
    rw [MvPolynomial.eval_eq']
    simp only [mul_pow,Finset.prod_mul_distrib]
    rw [order.sum_comp (fun t:Q.support => MvPolynomial.coeff t.val Q*mono t.val (L a)*mono t.val (R c))]
    rw [Finset.sum_coe_sort Q.support (fun t => MvPolynomial.coeff t Q*mono t (L a)*mono t (R c))]
    apply Finset.sum_congr rfl
    intro t _; simp [mono,mul_assoc]

theorem sign_realization {A C:Type*} {r:ℕ} (L:A→Fin r→ℝ) (R:C→Fin r→ℝ) (D:ℝ→Bool)
    (xs:List ℝ) (increasing:xs.Pairwise (·<·)) (seen:∀a c,(∑j,L a j*R c j)∈xs) :
    ∃n≤(r+switches D xs).choose (switches D xs),∃L':A→Fin n→ℝ,∃R':C→Fin n→ℝ,
      ∀a c,strictLabel (D (∑j,L a j*R c j)) (∑j,L' a j*R' c j) := by
  obtain ⟨P,deg,labels⟩ := decoder_polynomial D xs increasing
  obtain ⟨n,cost,l,s,eq⟩ := split_polynomial L R P deg
  exact ⟨n,cost,l,s,fun a c => eq a c ▸ labels _ (seen a c)⟩

end Paper7.ReadoutSwitches

#print axioms Paper7.ReadoutSwitches.sign_realization
