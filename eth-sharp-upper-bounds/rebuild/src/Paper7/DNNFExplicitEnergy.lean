import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A finite-support Poincare estimate for two jointly injective
outward maps. All sums are finite; no infinite graph theorem is assumed. -/
namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex
variable {V : Type} [DecidableEq V]

theorem normSq_compare (a b : ℂ) : 3*normSq a≤12*normSq (a-b)+4*normSq b := by
  simp only [normSq_apply,sub_re,sub_im]
  nlinarith [sq_nonneg (3*a.re-4*b.re),sq_nonneg (3*a.im-4*b.im)]

def mass (S : Finset V) (f : V→ℂ) : ℝ := ∑v∈S,normSq (f v)

def branchEnergy (S : Finset V) (f : V→ℂ) (child : V→Bool→V) : ℝ :=
  ∑v∈S,(normSq (f v-f (child v false))+normSq (f v-f (child v true)))

theorem children_mass (S : Finset V) (f : V→ℂ) (child : V→Bool→V)
    (injective : Function.Injective (fun p : V×Bool=>child p.1 p.2))
    (support : ∀v,v∉S→f v=0) :
    (∑v∈S,(normSq (f (child v false))+normSq (f (child v true))))≤mass S f := by
  let D:=S.product (Finset.univ : Finset Bool)
  let image:=D.image (fun p=>child p.1 p.2)
  have changeSum:(∑v∈S,(normSq (f (child v false))+normSq (f (child v true))))=
      ∑v∈image,normSq (f v) := by
    rw [Finset.sum_image (fun _ _ _ _ h=>injective h)]
    simp [D,Finset.sum_product,add_comm]
  have enlarged:mass S f=∑v∈S∪image,normSq (f v) := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro v _ outside
    rw [support v outside,map_zero]
  rw [changeSum,enlarged]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun v _ _=>normSq_nonneg (f v))

theorem finite_support_gap (S : Finset V) (f : V→ℂ) (child : V→Bool→V)
    (injective : Function.Injective (fun p : V×Bool=>child p.1 p.2))
    (support : ∀v,v∉S→f v=0) : mass S f≤6*branchEnergy S f child := by
  have each (v : V) : 6*normSq (f v)≤
      12*(normSq (f v-f (child v false))+normSq (f v-f (child v true)))+
        4*(normSq (f (child v false))+normSq (f (child v true))) := by
    have left:=normSq_compare (f v) (f (child v false))
    have right:=normSq_compare (f v) (f (child v true))
    linarith
  have sum:=Finset.sum_le_sum (s:=S) (fun v _=>each v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have childBound:=children_mass S f child injective support
  unfold mass branchEnergy at *
  rw [Finset.sum_add_distrib] at childBound ⊢
  linarith

#print axioms finite_support_gap
end Paper7.DNNF.Explicit
