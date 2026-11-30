import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Literal-weight placement on genuinely distinct Boolean variable names. -/

namespace Paper7.WeightedInjection

open scoped BigOperators Classical

variable {T V R : Type*} [Fintype T] [Fintype V] [CommMonoid R]

noncomputable def weights (mark : T → V) (a : T → R) (v : V) (b : Bool) : R :=
  if h : ∃ t, mark t=v then if b then a h.choose else 1 else 1

omit [Fintype V] in
theorem at_mark (mark : T → V) (hm : Function.Injective mark) (a : T → R) (t : T) (b : Bool) :
    weights mark a (mark t) b=if b then a t else 1 := by
  unfold weights
  have he : ∃ s, mark s=mark t := ⟨t,rfl⟩
  rw [dif_pos he]
  rw [hm he.choose_spec]

omit [Fintype V] in
theorem elsewhere (mark : T → V) (a : T → R) (v : V) (b : Bool)
    (hv : ¬ ∃ t, mark t=v) : weights mark a v b=1 := by simp [weights,hv]

theorem product (mark : T → V) (hm : Function.Injective mark) (a : T → R) (x : V → Bool) :
    (∏ v, weights mark a v (x v))=∏ t, if x (mark t) then a t else 1 := by
  let M := Finset.univ.image mark
  have hh : (∏ v∈M, weights mark a v (x v))=∏ v, weights mark a v (x v) := by
    apply Finset.prod_subset (Finset.subset_univ M)
    intro v _ hv
    apply elsewhere
    simpa [M] using hv
  rw [← hh]
  change (∏ v∈Finset.univ.image mark, weights mark a v (x v))=_
  rw [Finset.prod_image (fun _ _ _ _ h => hm h)]
  apply Finset.prod_congr rfl
  intro t _
  exact at_mark mark hm a t (x (mark t))

omit [Fintype V] in
theorem false_weight (mark : T → V) (a : T → R) (v : V) : weights mark a v false=1 := by
  unfold weights
  split_ifs <;> simp_all

#print axioms at_mark
#print axioms product
#print axioms false_weight

end Paper7.WeightedInjection
