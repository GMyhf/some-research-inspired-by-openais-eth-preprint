import Paper7.NativeMersennePolynomial
import Paper7.NativeMersenneRootKernel

/-! For each individual labelled tuple the actual printed source modes
give a rational identity. Factorials count repeated columns before
reduction to the requested modulus. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy MvPolynomial Equiv Matrix Finset
open scoped BigOperators

def multiplicity {I Z:Type*} [Fintype I] [Fintype Z] [DecidableEq Z] (col:I→Z):ℕ:=
  ∏b,(countOf col b).factorial

theorem multiplicity_ne_zero {I Z:Type*} [Fintype I] [Fintype Z] [DecidableEq Z] (col:I→Z):
    multiplicity col≠0:=Finset.prod_ne_zero_iff.mpr (fun _ _=>Nat.factorial_ne_zero _)

def sourceRows {I Z:Type*} (center t:Word (a+1)) (atRow:I→Word (a+1)) (index:Z→ℕ) (i:I) (b:Z):ℚ:=
  mode center t (atRow i) 2 (index b) (1:ℚ)

def copyMatrix {I Z:Type*} (t:Word (a+1)) (atRow:I→Word (a+1)) (index:Z→ℕ) (col:I→Z):Matrix I I ℚ:=
  Matrix.of (fun j i=>((distance t (atRow i):ℚ)⁻¹)^(index (col j)+1))

theorem column_factor {I Z:Type*} [Fintype I] [Fintype Z] [DecidableEq Z] [DecidableEq I]
    (center t:Word (a+1)) (atRow:I→Word (a+1)) (index:Z→ℕ) (col:I→Z)
    (odd_:∀i,Odd (gap t (atRow i))):
    (multiplicity col:ℚ)*rowSum col (sourceRows center t atRow index)=
      amplitude center t^Fintype.card I*(2:ℚ)^(∑i,index (col i))*(copyMatrix t atRow index col).permanent:=by
  rw [multiplicity,←labelled_copies,Matrix.permanent,Matrix.permanent,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro σ _
  simp only [Matrix.of_apply,sourceRows,fun i b=>printed_mode center t (atRow i) (odd_ i) b,
    copyMatrix,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [Finset.prod_pow_eq_pow_sum,Equiv.sum_comp σ (fun i=>index (col i))]

theorem matrix_order {Z:Type*} (j:ℕ) (t:Word (a+1)) (atRow:Fin (2^j-1)→Word (a+1))
    (index:Z→ℕ) (col:Fin (2^j-1)→Z) (odd_:∀i,Odd (gap t (atRow i))):
    (copyMatrix t atRow index col).permanent≠0 ∧
      padicValRat 2 (copyMatrix t atRow index col).permanent=(order (2^j-1):ℤ):=by
  apply valuation
  intro h i
  obtain ⟨u,hu⟩:=odd_ i
  have dx:Odd (distance t (atRow i)):=by
    refine ⟨u+2^a,?_⟩;rw [distance,hu,pow_succ];ring
  exact odd_pow (odd_inv (odd_int dx)) _

theorem entry_formula {Z:Type*} [Fintype Z] [DecidableEq Z] (j:ℕ) (center t:Word (a+1))
    (atRow:Fin (2^j-1)→Word (a+1)) (index:Z→ℕ) (col:Fin (2^j-1)→Z)
    (Q:MvPolynomial Z ℚ) (odd_:∀i,Odd (gap t (atRow i))):
    coeff (histogram col) (linearRows (sourceRows center t atRow index)*Q)=
      constantCoeff Q*amplitude center t^(2^j-1)*(2:ℚ)^(∑i,index (col i))*
      (copyMatrix t atRow index col).permanent/(multiplicity col:ℚ):=by
  have mult:(multiplicity col:ℚ)≠0:=by exact_mod_cast multiplicity_ne_zero col
  apply (eq_div_iff mult).mpr
  rw [pinned_rows];have c:=column_factor center t atRow index col odd_;rw [Fintype.card_fin] at c
  calc
    _=constantCoeff Q*((multiplicity col:ℚ)*rowSum col (sourceRows center t atRow index)):=by ring
    _= _:=by rw [c];ring

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.entry_formula
#print axioms Paper7.NativeMersenne.matrix_order
