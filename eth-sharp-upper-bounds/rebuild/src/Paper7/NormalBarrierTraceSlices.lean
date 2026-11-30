import Paper7.NormalBarrierFourier
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! The actual absolute-trace probe x_i(A,B)=Tr(A B^i). Nonzero
linear functionals give genuine nonzero polynomials, with at most
w-1 bad field points each. No unknown quotient is used to print a probe. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier LinearMap Finset Polynomial
open scoped BigOperators Classical
variable (K:Type) [Field K] [Fintype K] [Algebra F K] {w r:ℕ}
abbrev Form (w:ℕ) := Module.Dual F (X w)

noncomputable instance formFinite (w:ℕ) : Fintype (Form w) := Fintype.ofInjective (fun f:Form w=>(f:X w→F)) DFunLike.coe_injective

def coeff (f:Form w) (i:Fin w) : F := f (Pi.basisFun F (Fin w) i)
theorem expansion (f:Form w) (x:X w) : f x=∑i,x i*coeff f i := by
  calc
    _=f (∑i,(Pi.basisFun F (Fin w)).repr x i • Pi.basisFun F (Fin w) i) :=
      congrArg f ((Pi.basisFun F (Fin w)).sum_repr x).symm
    _=_ := by simp [coeff]

def polynomial (f:Form w) : Polynomial K := ∑i:Fin w,Polynomial.monomial i.val (algebraMap F K (coeff f i))

omit [Fintype K] in
theorem poly_ne {f:Form w} (nz:f≠0) : polynomial K f≠0 := by
  intro zero
  apply nz;apply LinearMap.ext;intro x
  change f x=0
  rw [expansion];apply Finset.sum_eq_zero;intro i _
  have e:=congrArg (fun p:Polynomial K=>p.coeff i.val) zero
  simp only [polynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true,Polynomial.coeff_zero] at e
  exact mul_eq_zero.mpr (Or.inr ((map_eq_zero (algebraMap F K)).mp e))

def roots (f:Form w) : Finset K := univ.filter fun b=>(polynomial K f).eval b=0

theorem root_bound {f:Form w} (nz:f≠0) (_hw:0<w) : (roots K f).card≤w-1 := by
  have le:(roots K f).card≤(polynomial K f).natDegree :=by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b h
    exact (Polynomial.mem_roots (poly_ne K nz)).mpr (mem_filter.mp h).2
  apply le.trans
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _;exact (Polynomial.natDegree_monomial_le _).trans (by have:=i.isLt;omega)

def probe (b:K) : K→ₗ[F]X w where
  toFun a i:=Algebra.trace F K (a*b^i.val)
  map_add' a c:=by ext i;simp [add_mul]
  map_smul' t a:=by ext i;simp [Algebra.smul_mul_assoc]

omit [Fintype K] in
theorem eval_polynomial (f:Form w) (b:K) :
    (polynomial K f).eval b=∑i,algebraMap F K (coeff f i)*b^i.val := by
  simp only [polynomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial]

omit [Fintype K] in
theorem probed_form (f:Form w) (b a:K) :
    f (probe K b a)=Algebra.trace F K (a*(polynomial K f).eval b) := by
  rw [expansion,eval_polynomial,Finset.mul_sum,map_sum]
  apply sum_congr rfl;intro i _
  change Algebra.trace F K (a*b^i.val)*coeff f i=Algebra.trace F K (a*(algebraMap F K (coeff f i)*b^i.val))
  rw [show a*(algebraMap F K (coeff f i)*b^i.val)=coeff f i • (a*b^i.val) by rw [Algebra.smul_def];ring,map_smul,smul_eq_mul,mul_comm]

theorem nonzero_composition (L:X w→ₗ[F]X r) (onto:Function.Surjective L) {f:Form r} (nz:f≠0) :
    f.comp L≠0 := by
  intro h
  apply nz;apply LinearMap.ext;intro y;obtain ⟨x,rfl⟩:=onto y
  exact DFunLike.congr_fun h x

def bad (L:X w→ₗ[F]X r) : Finset K :=
  (univ.erase (0:Form r)).biUnion fun f=>roots K (f.comp L)

theorem form_card (r:ℕ) : Fintype.card (Form r)=2^r := by
  rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
  rw [show Fintype.card F=2 by exact ZMod.card 2]
  congr 1;exact Module.finrank_fin_fun F

theorem bad_bound (L:X w→ₗ[F]X r) (onto:Function.Surjective L) (hw:0<w) :
    (bad K L).card≤(2^r-1)*(w-1) := by
  unfold bad
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑_f∈(univ.erase (0:Form r)),(w-1) := sum_le_sum fun f hf=>root_bound K
      (nonzero_composition L onto (ne_of_mem_erase hf)) hw
    _=_ := by simp [form_card]

theorem slice_onto (L:X w→ₗ[F]X r) (b:K) (good:b∉bad K L) :
    Function.Surjective (L.comp (probe K b)) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f zero
  by_contra nz
  have nonzero:(polynomial K (f.comp L)).eval b≠0:=by
    intro h;exact good (mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨nz,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  haveI : FiniteDimensional F K := Module.Finite.of_finite
  have nd:=traceForm_nondegenerate F K ((polynomial K (f.comp L)).eval b)
  apply nonzero;apply nd;intro a
  rw [Algebra.traceForm_apply,mul_comm,←probed_form]
  exact DFunLike.congr_fun zero a

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.bad_bound
#print axioms Paper7.NormalBarrier.TraceSlices.slice_onto
