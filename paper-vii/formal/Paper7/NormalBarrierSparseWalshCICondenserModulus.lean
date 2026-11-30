import Paper7.NormalBarrierSparseWalshCICondenserAlgebra
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! An explicit degree comparable to the input width can be used
in the outer condenser modulus. When 3 divides q-1 a field element
outside the cubes exists. For any such coefficient, X^(3^e)-a is
irreducible. This permits enumeration only over the small seed field. -/
noncomputable section
universe u
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open Polynomial IntermediateField
open scoped Polynomial BigOperators Classical

theorem noncube {K : Type*} [Field K] [Fintype K] (third : 3∣Fintype.card K-1) :
    ∃a:K,∀z:K,z^3≠a := by
  by_contra! onto
  obtain ⟨t,qt⟩:=third
  have positive : 0<t := by have:=Fintype.one_lt_card (α:=K);omega
  have all_ (v : Kˣ) : v^t=1 := by
    obtain ⟨z,hz⟩:=onto (v:K)
    have zn : z≠0 := by intro e;subst z;simp only [zero_pow (by decide : (3:ℕ)≠0)] at hz;exact v.ne_zero hz.symm
    apply Units.ext
    change (v:K)^t=1
    rw [←hz,←pow_mul,←qt]
    exact FiniteField.pow_card_sub_one_eq_one _ zn
  have awful := (FiniteField.forall_pow_eq_one_iff (K:=K) t).mp all_
  have :=Nat.le_of_dvd positive awful
  omega

theorem cubic_tower {K : Type u} [Field K] (e : ℕ) (a : K) (notCube : ∀z:K,z^3≠a) :
    Irreducible (X^(3^e)-C a) := by
  induction e generalizing K with
  | zero=>simpa using irreducible_X_sub_C a
  | succ e ih=>
    have base : Irreducible (X^3-C a) := X_pow_sub_C_irreducible_of_prime Nat.prime_three notCube
    have step_ := @Polynomial.irreducible_comp K _ (X^3-C a) (X^(3^e))
      (monic_X_pow_sub_C a (by decide : (3:ℕ)≠0)) (monic_X_pow _) base
    have comp : Irreducible ((X^3-C a).comp (X^(3^e))) := by
      apply step_
      intro E _ _ x minx
      have integral : IsIntegral K x := by
        by_contra notIntegral
        rw [minpoly.eq_zero notIntegral] at minx
        exact (X_pow_sub_C_ne_zero (by decide : 0<(3:ℕ)) a) minx.symm
      have norm_root : Algebra.norm K (AdjoinSimple.gen K x)=a := by
        rw [←adjoin.powerBasis_gen integral,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
        simp [minpoly_gen,minx];ring
      have noCube (z:K⟮x⟯) : z^3≠AdjoinSimple.gen K x := by
        intro eq
        exact notCube (Algebra.norm K z) (by rw [←map_pow,eq,norm_root])
      simpa only [Polynomial.map_pow,map_X] using ih (AdjoinSimple.gen K x) noCube
    rw [show 3^(e+1)=3^e*3 from pow_succ ..]
    simpa only [sub_comp,Polynomial.pow_comp,X_comp,C_comp,←pow_mul] using comp

theorem degree_choice (w : ℕ) : ∃e,w≤3^e ∧ 3^e≤3*(w+1) := by
  have reachable : ∃e,w≤3^e := ⟨w,(Nat.le_of_lt (Nat.lt_pow_self (by decide) (n:=w)))⟩
  let e:=Nat.find reachable
  have enough : w≤3^e:=Nat.find_spec reachable
  refine ⟨e,enough,?_⟩
  cases eq:e with
  | zero=>simp;omega
  | succ k=>
    have before : k<Nat.find reachable := by change k<e;omega
    have last:=Nat.find_min reachable before
    rw [pow_succ];omega

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.cubic_tower
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.noncube
