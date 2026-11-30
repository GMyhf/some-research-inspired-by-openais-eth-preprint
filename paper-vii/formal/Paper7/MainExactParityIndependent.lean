import Paper7.MainParityCube
import Paper7.BooleanTop
import Mathlib.Algebra.Polynomial.BigOperators

/-! The independent-incidence product has an actual nonzero coefficient at
the product of every top row monomial, including zero-width rows. -/
namespace Paper7.MainExactParity
open scoped BigOperators Polynomial
open MvPolynomial
variable {F:Type} [Fintype F] (s:F→ℕ)
abbrev Port:=Σ f,Fin (s f)

noncomputable def cubeRow (f:F):MvPolynomial (Port s) ℚ:=
  C (1/2:ℚ)*(1+∏ j:Fin (s f),(1-C (2:ℚ)*X (⟨f,j⟩:Port s)))

noncomputable def independent:=∏ f,cubeRow s f

theorem port_bound (p:Port s):(independent s).degreeOf p≤1:=by
  classical
  apply (degreeOf_prod_le p Finset.univ _).trans
  have single (f:F):(cubeRow s f).degreeOf p≤∑j:Fin (s f),if (⟨f,j⟩:Port s)=p then 1 else 0:=by
    apply (degreeOf_C_mul_le _ p _).trans
    apply (degreeOf_add_le p _ _).trans
    apply max_le
    · rw [←C_1,degreeOf_C];exact Nat.zero_le _
    · apply (degreeOf_prod_le p Finset.univ _).trans
      apply Finset.sum_le_sum;intro j _
      apply (degreeOf_sub_le p _ _).trans
      apply max_le
      · rw [←C_1,degreeOf_C];exact Nat.zero_le _
      · exact (degreeOf_C_mul_le _ p _).trans (by simp [degreeOf_X,eq_comm])
  calc
    _ ≤ ∑ f,∑j:Fin (s f),if (⟨f,j⟩:Port s)=p then 1 else 0:=Finset.sum_le_sum (fun f _=>single f)
    _ = 1:=by
      let d:Port s→ℕ:=fun q=>if q=p then 1 else 0
      change (∑f,∑j,d ⟨f,j⟩)=1
      rw [←Fintype.sum_sigma];simp [d]

noncomputable def imageRow (d:ℕ):ℚ[X]:=Polynomial.C (1/2:ℚ)*(1+(1-Polynomial.C (2:ℚ)*Polynomial.X)^d)
omit [Fintype F] in
theorem diagonal (f:F):BoxTop.collapse (cubeRow s f)=imageRow (s f):=by
  simp [cubeRow,BoxTop.collapse,imageRow]

def high (d:ℕ):ℚ:=if d=0 then 1 else (-2:ℚ)^d/2
theorem image (d:ℕ):(imageRow d).natDegree≤d ∧ (imageRow d).coeff d=high d:=by
  have lin:(1-Polynomial.C (2:ℚ)*Polynomial.X).natDegree≤1:=
    (Polynomial.natDegree_sub_le ..).trans (by simp)
  have pd:=Polynomial.natDegree_pow_le_of_le d lin
  have cf:(1-Polynomial.C (2:ℚ)*Polynomial.X).coeff 1=(-2:ℚ):=by simp [Polynomial.coeff_one]
  have power:((1-Polynomial.C (2:ℚ)*Polynomial.X)^d).coeff d=(-2:ℚ)^d:=by
    simpa only [Nat.mul_one,cf] using (Polynomial.coeff_pow_of_natDegree_le (m:=d) lin)
  have deg: (imageRow d).natDegree≤d:=by
    apply (Polynomial.natDegree_C_mul_le ..).trans
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp) (by simpa using pd))
  refine ⟨deg,?_⟩
  cases d with
  | zero=>norm_num [imageRow,high]
  | succ d=>
    simp only [imageRow,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_one,
      Nat.succ_ne_zero,ite_false,zero_add,power,high]
    ring

private theorem variableProduct {J:Type} (u:Finset J) (f:J→ℚ[X]) (d:J→ℕ) (bounds:∀i∈u,(f i).natDegree≤d i):
    (∏i∈u,f i).coeff (∑i∈u,d i)=∏i∈u,(f i).coeff (d i):=by
  classical
  induction u using Finset.induction with
  | empty=>simp
  | @insert i u hi ih=>
    have a:=bounds i (Finset.mem_insert_self ..)
    have b:=fun j (h:j∈u)=>bounds j (Finset.mem_insert_of_mem h)
    have dp: (∏j∈u,f j).natDegree≤∑j∈u,d j:=(Polynomial.natDegree_prod_le ..).trans (Finset.sum_le_sum b)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le a dp,ih b]

theorem independent_top:coeff (BoxTop.exponent 1) (independent s)=∏ f,high (s f):=by
  rw [←BoxTop.coefficient _ 1 (port_bound s),Nat.mul_one]
  simp only [independent,map_prod,diagonal,Port,Fintype.card_sigma,Fintype.card_fin]
  rw [variableProduct _ _ _ (fun f _=>(image (s f)).1)]
  exact Finset.prod_congr rfl (fun f _=>(image (s f)).2)

theorem independent_nonzero:coeff (BoxTop.exponent 1) (independent s)≠0:=by
  rw [independent_top]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold high
  split <;> norm_num

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.independent_top
#print axioms Paper7.MainExactParity.independent_nonzero
