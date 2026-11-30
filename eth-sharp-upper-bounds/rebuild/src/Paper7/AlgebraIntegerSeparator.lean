import Paper7.AlgebraNativeApproximation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rational descent and denominator clearing of coordinate separators for
the genuine finite union of scalar-parameterized circuit topologies. -/

namespace Paper7.NativeTopology

open BalancedFactors SharedCircuit MvPolynomial EuclideanCuts Finset
open scoped BigOperators nonZeroDivisors

variable {I J : Type}

noncomputable def rationalize (φ : ℂ →ₗ[ℚ] ℚ) (P : MvPolynomial I ℂ) : MvPolynomial I ℚ :=
  ∑m∈P.support,monomial m (φ (coeff m P))

/-- Every rational tuple commutes with a rational-linear coefficient
functional, even if the original coefficients are arbitrary complex numbers. -/
theorem rationalize_eval (φ : ℂ →ₗ[ℚ] ℚ) (P : MvPolynomial I ℂ) (x : I→ℚ) :
    eval x (rationalize φ P)=φ (eval (fun i => (x i:ℂ)) P) := by
  conv_rhs => rw [P.as_sum]
  simp only [rationalize,map_sum,eval_monomial]
  apply sum_congr rfl
  intro m _
  let a := m.prod fun i e => (x i)^e
  have he : (a:ℂ)=m.prod fun i e => (x i:ℂ)^e := by simp [a,Finsupp.prod]
  rw [←he]
  change φ (coeff m P)*a=φ (coeff m P*(a:ℂ))
  simpa [Algebra.smul_def,mul_comm] using (φ.map_smul a (coeff m P)).symm

/-- Clear every coefficient denominator at once while preserving the
monomials and multiplying every evaluation by a single nonzero integer. -/
theorem integral_multiple (P : MvPolynomial I ℚ) :
    ∃(A : MvPolynomial I ℤ) (b : ℤ),b≠0 ∧ map (Int.castRingHom ℚ) A=C (b:ℚ)*P := by
  classical
  let s := P.support
  let c := fun m => coeff m P
  let b := IsLocalization.commonDenom (nonZeroDivisors ℤ) s c
  let num := IsLocalization.integerMultiple (nonZeroDivisors ℤ) s c
  let A : MvPolynomial I ℤ := ∑ m:s,monomial m.val (num m)
  refine ⟨A,b.val,nonZeroDivisors.ne_zero b.property,?_⟩
  have sub (m : s) : ((num m:ℤ):ℚ)=(b.val:ℚ)*c m := by
    have h := IsLocalization.map_integerMultiple (nonZeroDivisors ℤ) s c m
    simpa [b,num,Submonoid.smul_def,zsmul_eq_mul] using h
  have hr : P=∑m:s,monomial m.val (c m) := by
    calc P=∑m∈s,monomial m (c m) := P.as_sum
         _=_ := (Finset.sum_attach s _).symm
  change map (Int.castRingHom ℚ) (∑m:s,monomial m.val (num m))=_
  conv_rhs => rw [hr]
  simp only [map_sum,map_monomial,Finset.mul_sum,C_mul_monomial]
  exact sum_congr rfl fun m _ => congrArg (monomial m.val) (sub m)

def coordinateOutputs (K : Type) [Field K] (m T : ℕ) (u : J→(Fin m→₀ℕ)) : Set (J→K) :=
  {y | ∃ (n : ℕ) (_ : n≤T) (P : Program (Node (Bare m K)) n) (out : Ref (Bare m K) n),
    ∀j,y j=coeff (u j) (bareOutput P out)}

theorem parameterized {K : Type} [Field K] [Algebra ℚ K] {m T : ℕ} (u : J→(Fin m→₀ℕ)) {y : J→K} :
    y∈coordinateOutputs K m T u ↔ ∃g : Shapes m T,∃t : Slot g.1.val→K,∀j,y j=aeval t (parameter g.2 (u j)) := by
  constructor
  · rintro ⟨n,hn,P,out,h⟩
    refine ⟨⟨⟨n,by omega⟩,shapeOf P out⟩,paramsOf P out,fun j => ?_⟩
    rw [parameter_eval,h]
    exact congrArg (coeff (u j)) (freeze P out X C).symm
  · rintro ⟨g,t,h⟩
    obtain ⟨n,g⟩ := g
    let p := instantiate g t
    refine ⟨n.val,by have := n.isLt; omega,p.1,p.2,fun j => ?_⟩
    rw [h,parameter_eval]
    exact congrArg (coeff (u j)) (instantiate_run g t X C).symm

theorem pull_eval {K : Type} [Field K] [Algebra ℚ K] (t : I→K) (k : J→MvPolynomial I ℚ)
    (P : MvPolynomial J ℚ) :
    aeval t (eval₂Hom C k P)=aeval (fun j => aeval t (k j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h h' => simp only [map_add,h,h']
  | mul_X P j h => simp only [map_mul,eval₂Hom_X',aeval_X,h]

/-- Preserve the degree bound of a complex separator on the genuine
circuit parameterizations while taking coefficients in the rationals. -/
theorem rational_separator {m T : ℕ} (u : J→(Fin m→₀ℕ)) (z : J→ℤ) (P : MvPolynomial J ℂ)
    (base : ∀y∈coordinateOutputs ℂ m T u,eval y P=0) (notZero : eval (fun j => (z j:ℂ)) P≠0) :
    ∃Q : MvPolynomial J ℚ,Q.totalDegree≤P.totalDegree ∧ eval (fun j => (z j:ℚ)) Q≠0 ∧
      ∀g : Shapes m T,eval₂Hom C (fun j => parameter g.2 (u j)) Q=0 := by
  classical
  obtain ⟨φ,hφ,_⟩ := (⊥ : Submodule ℚ ℂ).exists_dual_map_eq_bot_of_notMem (by simpa using notZero) inferInstance
  let Q := rationalize φ P
  have hQ : eval (fun j => (z j:ℚ)) Q≠0 := by
    rw [show Q=rationalize φ P from rfl,rationalize_eval]
    simpa using hφ
  have all (g : Shapes m T) : eval₂Hom C (fun j => parameter g.2 (u j)) Q=0 := by
    apply MvPolynomial.funext
    intro x
    change aeval x (eval₂Hom C (fun j => parameter g.2 (u j)) Q)=eval x 0
    rw [pull_eval,map_zero]
    change eval _ (rationalize φ P)=0
    rw [rationalize_eval]
    apply (congrArg φ (base _ ((parameterized u).mpr ⟨g,fun i => (x i:ℂ),fun j => ?_⟩))).trans (map_zero φ)
    symm
    change aeval (fun i => (x i:ℂ)) (parameter g.2 (u j))=_
    change _=(algebraMap ℚ ℂ) (aeval x (parameter g.2 (u j)))
    rw [map_aeval]; rfl
  exact ⟨Q,totalDegree_finsetSum_le (fun a ha => (totalDegree_monomial_le _ _).trans (le_totalDegree ha)),hQ,all⟩

/-- If an integral target lies outside the complex coefficient-border
circuit set, some integer polynomial vanishes on that entire complex set
and takes a nonzero integer value at the target. -/
theorem integer_separator {m T : ℕ} (u : J→(Fin m→₀ℕ)) (z : J→ℤ)
    (outside : ¬Border (coordinateOutputs ℂ m T u) (fun j => (z j:ℂ))) :
    ∃A : MvPolynomial J ℤ,eval z A≠0 ∧
      ∀y∈coordinateOutputs ℂ m T u,aeval y A=0 := by
  classical
  unfold Border at outside
  push_neg at outside
  obtain ⟨P,base,notZero⟩ := outside
  obtain ⟨Q,_,hQ,all⟩ := rational_separator u z P base notZero
  obtain ⟨A,b,hb,hm⟩ := integral_multiple Q
  have evaluate {K : Type} [Field K] [CharZero K] (y : J→K) :
      aeval y A=(b:K)*aeval y Q := by
    have h := congrArg (aeval y : MvPolynomial J ℚ →ₐ[ℚ] K) hm
    have left : aeval y (map (Int.castRingHom ℚ) A)=aeval y A := by
      change eval₂ (algebraMap ℚ K) y (map (Int.castRingHom ℚ) A)=eval₂ (algebraMap ℤ K) y A
      rw [eval₂_map,show (algebraMap ℚ K).comp (Int.castRingHom ℚ)=algebraMap ℤ K from Subsingleton.elim _ _]
    rw [left,map_mul,aeval_C] at h
    simpa using h
  refine ⟨A,?_,?_⟩
  · intro H
    have HH := evaluate (fun j => (z j:ℚ))
    have zero : aeval (fun j => (z j:ℚ)) A=0 := by
      change _=(algebraMap ℤ ℚ) (0:ℤ)
      rw [←H]
      change _=(algebraMap ℤ ℚ) (aeval z A)
      rw [map_aeval]; rfl
    rw [zero] at HH
    exact (mul_ne_zero (by exact_mod_cast hb) hQ) HH.symm
  · intro y hy
    obtain ⟨g,t,hy⟩ := (parameterized u).mp hy
    rw [evaluate,show y=(fun j => aeval t (parameter g.2 (u j))) from funext hy,←pull_eval,all,map_zero,mul_zero]

#print axioms rationalize_eval
#print axioms integral_multiple
#print axioms rational_separator
#print axioms parameterized
#print axioms integer_separator

end Paper7.NativeTopology
