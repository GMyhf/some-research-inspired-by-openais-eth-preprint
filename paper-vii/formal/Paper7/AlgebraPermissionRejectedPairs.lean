import Paper7.AlgebraPermissionConditionalLayout

/-! Two independent original owners retained only when both are eligible:
the signed expectation loses exactly the square of the surviving fraction. -/

namespace Paper7.PermissionRejectedPairs

open Finset MainAverage
open scoped Classical BigOperators

variable {E : Type} [Fintype E] (S : Finset E)

noncomputable def mask (f : S→ℚ) (e : E) := if h:e∈S then f ⟨e,h⟩ else 0

theorem one_sum (f : S→ℚ) : (∑ e, mask S f e)=∑ e:S, f e := by
  classical
  rw [←sum_subset (subset_univ S) (f:=mask S f) (by intro e _ out; simp [mask,out])]
  rw [←sum_coe_sort S (mask S f)]
  simp [mask]

noncomputable def onlyBoth (f : S×S→ℚ) (p : E×E) :=
  mask S (fun x=>mask S (fun y=>f (x,y)) p.2) p.1

theorem pair_sum (f : S×S→ℚ) : (∑ p, onlyBoth S f p)=∑ p:S×S,f p := by
  simp only [Fintype.sum_prod_type]
  have each (e : E) : (∑ y, onlyBoth S f (e,y))=mask S (fun x=>∑ z:S,f (x,z)) e := by
    classical
    by_cases he : e∈S
    · simp only [onlyBoth,mask,dif_pos he]
      exact one_sum S (fun y => f (⟨e,he⟩,y))
    · simp [onlyBoth,mask,he]
  simp only [each,one_sum]

noncomputable def fraction := (S.card:ℚ)/Fintype.card E

theorem mean_pair [Nonempty S] (f : S×S→ℚ) :
    mean (onlyBoth S f) = (fraction S)^2 * mean f := by
  letI : Nonempty E := ⟨(Classical.arbitrary S).val⟩
  have n : (Fintype.card E:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=E)
  have s : (S.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr (Finset.nonempty_coe_sort.mp inferInstance)).ne'
  rw [mean,mean,pair_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
  simp only [fraction,Nat.cast_mul]
  field_simp

theorem covariance [Nonempty S] (b:S→ℚ) (c:E→Bool) :
    mean (onlyBoth S (PairBias.kernel b (fun x:S=>c x.val))) =
      (fraction S)^2 * mean (fun x:S=>b x*PairBias.centered (fun y:S=>c y.val) x) := by
  rw [mean_pair,PairBias.independent_cov]

#print axioms pair_sum
#print axioms covariance

end Paper7.PermissionRejectedPairs
