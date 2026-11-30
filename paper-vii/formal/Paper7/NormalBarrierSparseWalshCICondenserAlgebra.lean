import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Paper7.NormalBarrierQuotientWalsh

/-! Bounded coefficient families and base-u monomials used in the
Parvaresh--Vardy condenser interpolation argument. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open Polynomial Finset
open scoped BigOperators Classical Polynomial
variable {K : Type*} [Field K]

def series (v : Fin n→K) : K[X] := ∑i,monomial i.val (v i)

theorem coef (v : Fin n→K) (i : Fin n) : (series v).coeff i.val=v i := by
  simp [series,finset_sum_coeff,coeff_monomial,Fin.val_inj]

theorem series_zero (v : Fin n→K) : series v=0 ↔ v=0 := by
  constructor
  · intro eq;funext i
    exact (coef v i).symm.trans (by rw [eq];rfl)
  · rintro rfl;simp [series]

theorem series_deg (v : Fin n→K) : (series v).natDegree≤n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by have:=i.isLt;omega)

theorem series_eval (v : Fin n→K) (a : K) : (series v).eval a=∑i,v i*a^i.val := by
  simp [series,eval_finset_sum]

def digit (u j i : ℕ) := (j/u^i)%u

theorem digits (u : ℕ) (positive : 0<u) (m j : ℕ) (fits : j<u^m) :
    (∑i:Fin m,u^i.val*digit u j i.val)=j := by
  induction m generalizing j with
  | zero=>simp only [pow_zero] at fits;simp only [Finset.univ_eq_empty,Finset.sum_empty];omega
  | succ m ih=>
    have cap : j/u<u^m := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [pow_succ] using fits)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,digit,one_mul,Nat.div_one,Fin.val_succ]
    have each (i : Fin m) : u^(i.val+1)*((j/u^(i.val+1))%u)=u*(u^i.val*digit u (j/u) i.val) := by
      rw [pow_succ' u,←Nat.div_div_eq_div_mul];simp only [digit,Nat.mul_assoc]
    simp_rw [each,←Finset.mul_sum,ih _ cap]
    exact Nat.mod_add_div j u

theorem mono_eval (u m j : ℕ) (positive : 0<u) (fits : j<u^m) (z : K) :
    (∏i:Fin m,(z^(u^i.val))^(digit u j i.val))=z^j := by
  simp_rw [←pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, digits u positive m j fits]

theorem eval_zero_from_degree [Fintype K] (p : K[X]) (small : p.natDegree<Fintype.card K)
    (all_ : ∀a:K,p.eval a=0) : p=0 := by
  by_contra nz
  have bound : (univ:Finset K).card≤p.natDegree :=
    Polynomial.card_le_degree_of_subset_roots (fun a _=>(Polynomial.mem_roots nz).mpr (all_ a))
  rw [card_univ] at bound;omega

theorem interpolate {I J : Type*} [Fintype I] [Fintype J] (W : J→I→K)
    (less : Fintype.card J<Fintype.card I) : ∃c:I→K,c≠0 ∧ ∀j,∑i,c i*W j i=0 := by
  let L : (I→K)→ₗ[K](J→K) := {
    toFun c j:=∑i,c i*W j i
    map_add' a b:=by funext j;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' a c:=by funext j;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum] }
  have not_inj : ¬Function.Injective L := by
    intro inj
    have bound:=L.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_fintype_fun_eq_card] at bound
    omega
  by_contra! h
  apply not_inj
  rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  by_contra hzero
  obtain ⟨j,hj⟩:=h x hzero
  exact hj (congrFun (LinearMap.mem_ker.mp hx) j)

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.interpolate
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.mono_eval
