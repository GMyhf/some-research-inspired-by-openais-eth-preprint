import Paper7.AlgebraMaskRank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! An arbitrary rectangular matrix and its identity wire of rank r
are related by actual, independent local linear maps in both directions.
Only restriction monotonicity and the copy normalization enter the price
calculation. -/

namespace Paper7.TwoSitePrice
open scoped Matrix
variable {K I J:Type} [Field K] [Fintype I] [Fintype J]

theorem split_wire (M:Matrix I J K) :
    (∃ (A:Matrix I (Fin M.rank) K) (B:Matrix (Fin M.rank) J K),A*(1:Matrix (Fin M.rank) (Fin M.rank) K)*B=M) ∧
    (∃ (U:Matrix (Fin M.rank) I K) (V:Matrix J (Fin M.rank) K),U*M*V=1) := by
  classical
  let f:=Matrix.toLin' M
  let C:=LinearMap.range f
  have dim:Module.finrank K C=M.rank:=by rw [Matrix.rank];rfl
  let e:= (Module.finBasisOfFinrankEq K C dim).equivFun
  let a:=C.subtype.comp e.symm.toLinearMap
  let b:=e.toLinearMap.comp f.rangeRestrict
  obtain ⟨l,hl⟩:=C.subtype.exists_leftInverse_of_injective C.ker_subtype
  obtain ⟨r,hr⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let u:=e.toLinearMap.comp l
  let v:=r.comp e.symm.toLinearMap
  constructor
  · refine ⟨LinearMap.toMatrix' a,LinearMap.toMatrix' b,?_⟩
    rw [Matrix.mul_one,←LinearMap.toMatrix'_comp]
    refine Eq.trans ?_ (LinearMap.toMatrix'_toLin' M)
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext;intro z
    change ((e.symm (e (f.rangeRestrict z)) : C):I→K)=f z
    rw [e.symm_apply_apply];rfl
  · refine ⟨LinearMap.toMatrix' u,LinearMap.toMatrix' v,?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext;intro z
    change e (l (f (r (e.symm z))))=z
    have hh:=LinearMap.congr_fun hr (e.symm z)
    have hh':f (r (e.symm z))=C.subtype (e.symm z):=congrArg Subtype.val hh
    have hk:=LinearMap.congr_fun hl (e.symm z)
    change l (C.subtype (e.symm z))=e.symm z at hk
    rw [hh',hk,e.apply_symm_apply]

/-- A price on a pair of fixed sites a distance L apart. The three
fields are exactly the external local linear restriction, normalized
identity-copy and zero conventions used at two sites. -/
structure Laws (K:Type) [Field K] (L:ℝ) where
  value {I J:Type} [Fintype I] [Fintype J] (M:Matrix I J K) : WithBot ℝ
  restrict {I J U V:Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (M:Matrix I J K) (a:Matrix U I K) (b:Matrix J V K) : value (a*M*b)≤value M
  copy (n:ℕ) (hn:0<n) : value (1:Matrix (Fin n) (Fin n) K)=((L*Real.logb 2 n:ℝ):WithBot ℝ)
  zero {I J:Type} [Fintype I] [Fintype J] : value (0:Matrix I J K)=⊥

theorem normalized {L:ℝ} (P:Laws K L) (M:Matrix I J K) (hp:0<M.rank) :
    P.value M=((L*Real.logb 2 M.rank:ℝ):WithBot ℝ) := by
  obtain ⟨⟨a,b,ab⟩,⟨u,v,uv⟩⟩:=split_wire M
  have lo:=P.restrict M u v
  have hi:=P.restrict (1:Matrix (Fin M.rank) (Fin M.rank) K) a b
  rw [ab,P.copy _ hp] at hi
  rw [uv,P.copy _ hp] at lo
  exact le_antisymm hi lo

theorem zero_iff (M:Matrix I J K) : M.rank=0 ↔ M=0 := by
  constructor
  · intro h
    obtain ⟨a,b,hm⟩:=(split_wire M).1
    have hempty:IsEmpty (Fin M.rank):=h ▸ inferInstanceAs (IsEmpty (Fin 0))
    letI:=hempty
    ext i j;rw [←hm,Matrix.mul_apply];simp
  · rintro rfl;exact Matrix.rank_zero

#print axioms split_wire
#print axioms normalized
#print axioms zero_iff
end Paper7.TwoSitePrice
