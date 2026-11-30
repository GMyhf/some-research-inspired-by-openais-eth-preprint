import Paper7.MainHermiteAlgebra
import Paper7.FinitePrecisionNativeProbes

/-! The full, unequal-multiplicity CRT origin row and its application
to the recovered coefficients of the actual scaled local probe charts. -/

namespace Paper7.NativeHermite

open Polynomial HermiteJetTransport Finset
open scoped Polynomial BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] [Algebra ℚ A]

noncomputable def origin (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) :
    ((i : I)→Jet (x i) (n i)) →ₗ[ℚ] ℚ :=
  (lcoeff ℚ 0).comp ((degreeLT ℚ (∑i,n i)).subtype.comp (hermiteEquiv x hx n).symm.toLinearMap)

noncomputable def localRow (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (i : I) :=
  (origin x hx n).comp (LinearMap.single ℚ (fun i => Jet (x i) (n i)) i)

noncomputable def weight (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (i : I) (j : Fin (n i)) : ℚ :=
  localRow x hx n i (jet (x i) (n i) ((X-C (x i))^j.val))

theorem rational (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (F : ℚ[X]) (hF : F.degree<↑(∑i,n i)) :
    F.coeff 0=∑i,∑j:Fin (n i),weight x hx n i j*(taylor (x i) F).coeff j.val := by
  let pp : degreeLT ℚ (∑i,n i) := ⟨F,mem_degreeLT.mpr hF⟩
  let y : (i : I)→Jet (x i) (n i) := fun i => jet (x i) (n i) F
  have hy : (hermiteEquiv x hx n) pp=y := rfl
  have back : (hermiteEquiv x hx n).symm y=pp := (hermiteEquiv x hx n).symm_apply_eq.mpr hy.symm
  have ho : origin x hx n y=F.coeff 0 := congrArg (fun v : degreeLT ℚ (∑i,n i) => v.val.coeff 0) back
  calc
    _ = origin x hx n y := ho.symm
    _ = origin x hx n (∑i,(LinearMap.single ℚ _ i) (y i)) :=
      congrArg _ (LinearMap.sum_single_apply (fun i => Jet (x i) (n i)) y).symm
    _ = ∑i,localRow x hx n i (y i) := map_sum _ _ _
    _ = _ := by
      apply sum_congr rfl; intro i _
      change localRow x hx n i (jet (x i) (n i) F)=_
      rw [MainHermite.jet_expansion,map_sum]
      apply sum_congr rfl; intro j _
      rw [map_smul,smul_eq_mul,mul_comm]; rfl

noncomputable def form (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) : A[X]→ₗ[A]A :=
  ∑i,∑j:Fin (n i),algebraMap ℚ A (weight x hx n i j) •
    ((lcoeff A j.val).comp (taylor (algebraMap ℚ A (x i))))

theorem act (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (F : A[X]) :
    form x hx n F=∑i,∑j:Fin (n i),algebraMap ℚ A (weight x hx n i j)*(taylor (algebraMap ℚ A (x i)) F).coeff j.val := by
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,lcoeff_apply,smul_eq_mul]

theorem restored (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (F : A[X]) (hF : F.degree<↑(∑i,n i)) :
    F.eval 0=form x hx n F := by
  rw [←coeff_zero_eq_eval_zero]
  change (lcoeff A 0) F=form x hx n F
  rw [MainHermite.linear_support (lcoeff A 0),MainHermite.linear_support (form x hx n)]
  apply sum_congr rfl; intro j hj; congr 1
  have hj' := (le_degree_of_mem_supp j hj).trans_lt hF
  have e := congrArg (algebraMap ℚ A) (rational x hx n ((X:ℚ[X])^j) (by rwa [degree_X_pow]))
  simp only [map_sum,map_mul,MainHermite.map_taylor_coeff,Polynomial.map_pow,map_X] at e
  rw [←coeff_map,Polynomial.map_pow,map_X] at e
  simpa only [act] using e

noncomputable def chart (t α : ℚ) (F : A[X]) := F.comp (C (algebraMap ℚ A t)+C (algebraMap ℚ A α)*X)

theorem chart_coeff (t α : ℚ) (F : A[X]) (j : ℕ) :
    (chart t α F).coeff j=((taylor (algebraMap ℚ A t) F).coeff j)*(algebraMap ℚ A α)^j := by
  rw [←comp_C_mul_X_coeff,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm]
  rfl

noncomputable def recover (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (α : ℚ)
    (data : (i : I)→Fin (n i)→A) :=
  ∑i,∑j:Fin (n i),algebraMap ℚ A (weight x hx n i j/α^j.val)*data i j

theorem recovery (x : I→ℚ) (hx : Function.Injective x) (n : I→ℕ) (α : ℚ) (ha : α≠0)
    (F : A[X]) (hF : F.degree<↑(∑i,n i)) :
    recover x hx n α (fun i j => (chart (x i) α F).coeff j.val)=F.eval 0 := by
  rw [restored x hx n F hF,act,recover]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  rw [chart_coeff]
  have ee := congrArg (algebraMap ℚ A) (div_mul_cancel₀ (weight x hx n i j) (pow_ne_zero j.val ha))
  rw [map_mul,map_pow] at ee
  linear_combination (taylor ((algebraMap ℚ A) (x i)) F).coeff j.val * ee

#print axioms rational
#print axioms restored
#print axioms chart_coeff
#print axioms recovery

end Paper7.NativeHermite
