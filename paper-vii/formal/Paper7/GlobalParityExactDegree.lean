import Paper7.NormalBarrierBinaryModulusSearch
import Paper7.GlobalParityWitnessPolynomial

/-! In the field with 2^m elements, any element of proper minimal
degree lies among the roots of X^(2^d)-X for a positive d ≤ m/2.
The argument counts actual elements, including m=2 and m=3. -/
noncomputable section
namespace Paper7.GlobalParityExactDegree
open Polynomial Finset IntermediateField
open scoped IntermediateField Classical BigOperators
abbrev F:=ZMod 2
def degree {K:Type} [Field K] [Algebra F K] (x:K):=(minpoly F x).natDegree
theorem prescribed_power {K:Type} [Field K] [Fintype K] [Algebra F K] (x:K):x^(2^degree x)=x:=by
  let E:=F⟮x⟯
  letI :Fintype E:=Fintype.ofFinite E
  let y:E:=⟨x,mem_adjoin_simple_self F x⟩
  let basis:=IsNoetherian.finsetBasis F E
  have card:Fintype.card E=2^degree x:=by
    rw [Module.card_fintype basis,←Module.finrank_eq_card_basis basis,ZMod.card]
    change 2^Module.finrank F F⟮x⟯=_
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite F x)];rfl
  have fp:=FiniteField.pow_card y
  rw [card] at fp
  exact congrArg (fun z:E=>(z:K)) fp
theorem proper {K:Type} [Field K] [Fintype K] [Algebra F K] (x:K) (m:ℕ)
    (rank:Module.finrank F K=m) (not_:degree x≠m):0<degree x ∧ degree x≤m/2:=by
  let E:=F⟮x⟯
  have tower:=Module.finrank_mul_finrank F E K
  have dim:Module.finrank F E=degree x:=IntermediateField.adjoin.finrank (IsIntegral.of_finite F x)
  rw [dim,rank] at tower
  have d:0<degree x:=minpoly.natDegree_pos (IsIntegral.of_finite F x)
  have c:0<Module.finrank E K:=Module.finrank_pos
  have nt:2≤Module.finrank E K:=by
    by_contra! small;have one:Module.finrank E K=1:=by omega
    rw [one,Nat.mul_one] at tower;exact not_ tower
  refine ⟨d,?_⟩;have b:=Nat.mul_le_mul_left (degree x) nt;rw [tower] at b;omega
def fixed (K:Type) [Field K] [Fintype K] (d:ℕ):Finset K:=univ.filter fun x=>x^(2^d)=x
theorem fixed_bound (K:Type) [Field K] [Fintype K] (d:ℕ) (pos:0<d):(fixed K d).card≤2^d:=by
  let p:Polynomial K:=X^(2^d)-X
  have high:1<2^d:=Nat.one_lt_pow pos.ne' (by decide)
  have nonz:p≠0:=FiniteField.X_pow_card_sub_X_ne_zero K high
  have deg:p.natDegree=2^d:=FiniteField.X_pow_card_sub_X_natDegree_eq K high
  rw [←deg];apply Polynomial.card_le_degree_of_subset_roots
  intro x hx;apply (Polynomial.mem_roots nonz).mpr
  change p.eval x=0;simpa only [p,eval_sub,eval_pow,eval_X,sub_eq_zero] using (mem_filter.mp hx).2
def low (K:Type) [Field K] [Fintype K] (k:ℕ):Finset K:=(range k).biUnion (fun j=>fixed K (j+1))
theorem low_card (K:Type) [Field K] [Fintype K] (k:ℕ):(low K k).card+2≤2^(k+1):=by
  induction k with
  | zero=>simp [low]
  | succ k ih=>
    have u:low K (k+1)=fixed K (k+1)∪low K k:=by rw [low,range_add_one,biUnion_insert];rfl
    rw [u];have union_:=card_union_le (fixed K (k+1)) (low K k)
    have bound_:=fixed_bound K (k+1) (Nat.succ_pos k)
    rw [pow_succ _ (k+1)];omega
def full (K:Type) [Field K] [Fintype K] [Algebra F K] (m:ℕ):Finset K:=univ.filter fun x=>degree x=m
theorem full_size {K:Type} [Field K] [Fintype K] [Algebra F K] (m:ℕ) (atleast:2≤m)
    (rank:Module.finrank F K=m) (size:Fintype.card K=2^m):2^(m-1)≤(full K m).card:=by
  have contained:(full K m)ᶜ⊆low K (m/2):=by
    intro x hx;have not_:degree x≠m:=by simpa [full] using hx
    obtain ⟨positive,small⟩:=proper x m rank not_
    apply mem_biUnion.mpr;refine ⟨degree x-1,mem_range.mpr (by omega),?_⟩
    change x∈fixed K (degree x-1+1);rw [Nat.sub_add_cancel positive]
    exact mem_filter.mpr ⟨mem_univ _,prescribed_power x⟩
  have max_:=(card_le_card contained).trans (show (low K (m/2)).card≤2^(m-1) by
    have sum_:=low_card K (m/2)
    by_cases two:m=2
    · rw [two] at sum_ ⊢;norm_num at sum_ ⊢;omega
    · have exp:m/2+1≤m-1:=by omega
      have powers:=Nat.pow_le_pow_right (by decide:0<2) exp;omega)
  have sum_:=Finset.card_compl_add_card (full K m);rw [size] at sum_
  have equation:2^m=2^(m-1)*2:=by conv_lhs=>rw [show m=m-1+1 by omega,pow_succ]
  omega
#print axioms full_size
end Paper7.GlobalParityExactDegree
end
