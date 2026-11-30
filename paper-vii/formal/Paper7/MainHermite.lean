import HermiteJetTransport
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Fin

/-! The actual origin row acting on Taylor coefficients. The coefficients
of this row are rational and independent of the coefficient algebra. -/

namespace Paper7.MainHermite

open Polynomial HermiteJetTransport
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

theorem jet_expansion (t : ℚ) (J : ℕ) (p : ℚ[X]) :
    jet t J p=∑ j : Fin J, (taylor t p).coeff j.val • jet t J ((X-C t)^j.val) := by
  classical
  let q := taylor t p
  let F (j : ℕ) := q.coeff j • jet t J ((X-C t)^j)
  have term (j : ℕ) : jet t J (C (q.coeff j) * (X-C t)^j)=F j := by
    change (Ideal.Quotient.mkₐ ℚ (nodeIdeal t J)) (C (q.coeff j)*_) = _
    rw [← Polynomial.smul_eq_C_mul,map_smul]
    rfl
  have hJ (j : ℕ) (hj : J≤j) : F j=0 := by
    have hzero : jet t J ((X-C t)^j)=0 := (jet_zero_iff ..).2 (pow_dvd_pow _ hj)
    simp only [F,hzero,smul_zero]
  calc
    _ = jet t J (q.sum fun j c => C c*(X-C t)^j) := congrArg _ (sum_taylor_eq p t).symm
    _ = ∑ j∈q.support, F j := by simp only [Polynomial.sum_def,map_sum,term]
    _ = ∑ j∈q.support ∪ Finset.range J, F j := Finset.sum_subset Finset.subset_union_left (by
      intro j hj hq
      obtain h := (Finset.mem_union.mp hj).resolve_left hq
      simp [F,notMem_support_iff.mp hq])
    _ = ∑ j∈Finset.range J, F j := (Finset.sum_subset Finset.subset_union_right (by
      intro j _ hj
      exact hJ j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))))).symm
    _ = _ := (Fin.sum_univ_eq_sum_range F J).symm

noncomputable def origin (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) :
    ((i : I)→Jet (t i) J) →ₗ[ℚ] ℚ :=
  (lcoeff ℚ 0).comp ((degreeLT ℚ (∑ _i : I,J)).subtype.comp
    (hermiteEquiv t ht (fun _ => J)).symm.toLinearMap)

noncomputable def localOrigin (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (i : I) :
    Jet (t i) J →ₗ[ℚ] ℚ :=
  (origin t ht J).comp (LinearMap.single ℚ (fun k => Jet (t k) J) i)

noncomputable def weight (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (i : I) (j : Fin J) : ℚ :=
  localOrigin t ht J i (jet (t i) J ((X-C (t i))^j.val))

theorem rational_origin (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (p : ℚ[X])
    (hd : p.degree < ↑(Fintype.card I*J)) :
    p.coeff 0=∑ i, ∑ j : Fin J, weight t ht J i j*(taylor (t i) p).coeff j.val := by
  let pp : degreeLT ℚ (∑ _i : I,J) := ⟨p,mem_degreeLT.mpr (by simpa using hd)⟩
  let y : (i : I)→Jet (t i) J := fun i => jet (t i) J p
  have hy : (hermiteEquiv t ht (fun _ => J)) pp=y := rfl
  have hback : (hermiteEquiv t ht (fun _ => J)).symm y=pp :=
    (hermiteEquiv t ht (fun _ => J)).symm_apply_eq.mpr hy.symm
  have ho : origin t ht J y=p.coeff 0 := congrArg (fun v : degreeLT ℚ (∑ _i : I,J) => v.val.coeff 0) hback
  calc
    _ = origin t ht J y := ho.symm
    _ = origin t ht J (∑ i, (LinearMap.single ℚ _ i) (y i)) :=
      congrArg _ (LinearMap.sum_single_apply (fun i => Jet (t i) J) y).symm
    _ = ∑ i, localOrigin t ht J i (y i) := map_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change localOrigin t ht J i (jet (t i) J p)=_
      rw [jet_expansion,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl

end Paper7.MainHermite

#print axioms Paper7.MainHermite.jet_expansion
#print axioms Paper7.MainHermite.rational_origin
