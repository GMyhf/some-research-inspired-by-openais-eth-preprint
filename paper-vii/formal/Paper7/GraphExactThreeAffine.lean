import Paper7.HamiltonianCircuitRegisters
import Paper7.HomogeneousCompilation

/-! Materialize one arbitrary affine polynomial from individual scalars and variables. -/
namespace Paper7.GraphExactThree
open BalancedFactors TreeDescent MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {g n : ℕ}

private theorem single_or_zero (m : Fin g →₀ ℕ) (h : m.sum (fun _ e=>e)≤1) :
    m=0 ∨ ∃i,m=Finsupp.single i 1 := by
  by_cases hz:m=0
  · exact Or.inl hz
  · right
    have pos : 0<m.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hz)
    have low : m.support.card≤m.sum (fun _ e=>e) := by
      change m.support.card≤∑i∈m.support,m i
      calc
        _ = ∑i∈m.support,1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi=>Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    obtain ⟨i,b,nz,eq⟩:=Finsupp.card_support_eq_one'.mp (by omega : m.support.card=1)
    subst m
    simp [Finsupp.sum_single_index] at h
    obtain rfl:b=1:=by omega
    exact ⟨i,rfl⟩

theorem affine_expansion (f : AffineLeaf (Fin g) K) :
    C (coeff 0 f.val)+∑i,C (coeff (Finsupp.single i 1) f.val)*X i=f.val := by
  classical
  ext m
  simp only [coeff_add,coeff_C,coeff_sum,coeff_C_mul,coeff_X']
  by_cases zero:m=0
  · subst m;simp
  · by_cases one:∃i,m=Finsupp.single i 1
    · obtain ⟨i,rfl⟩:=one
      simp [Ne.symm zero,Finsupp.single_eq_single_iff,Finset.sum_ite_eq']
    · have absent:m∉f.val.support:=by
        intro hm
        exact (single_or_zero m ((le_totalDegree hm).trans f.property)).elim zero one
      have hz:coeff m f.val=0:=notMem_support_iff.mp absent
      have all_ (i:Fin g):Finsupp.single i 1≠m:=fun e=>one ⟨i,e.symm⟩
      simp [Ne.symm zero,all_,hz]

noncomputable def affineExpr (f : AffineLeaf (Fin g) K) : Expr K (Fin g⊕Fin n) :=
  .binary .add (.atom (.inr (coeff 0 f.val))) (sumExpr g (fun i=>
    .binary .mul (.atom (.inr (coeff (Finsupp.single i 1) f.val))) (.atom (.inl (.inl i)))))

theorem affine_value (f : AffineLeaf (Fin g) K) (v:Fin n→MvPolynomial (Fin g) K) :
    (affineExpr f).evalMap C (Sum.elim X v)=f.val := by
  simpa only [affineExpr,Expr.evalMap,Wire.evalMap,Op.eval,Sum.elim_inr,Sum.elim_inl,
    HomogeneousCompilation.sumExpr_evalMap] using affine_expansion f

theorem affine_cost (f : AffineLeaf (Fin g) K) : (affineExpr (n:=n) f).ops=2*g+1 := by
  simp [affineExpr,Expr.ops,sumExpr_ops];omega

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.affine_expansion
#print axioms Paper7.GraphExactThree.affine_cost
