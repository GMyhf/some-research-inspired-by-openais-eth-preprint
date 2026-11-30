import Paper7.AlgebraPermissionZetaMatrix
import Mathlib.Data.List.Sort

/-! An explicit presentation of the complete side cube in increasing
cardinality order gives lower unitriangular zeta and Möbius matrices,
including ties among different subsets. -/
namespace Paper7.PermissionZetaOrder
open Finset PermissionZetaMatrix
open scoped Classical
noncomputable section
variable {I:Type}[Fintype I]
def support (x:Bits I):Finset I:=univ.filter (fun i=>x i=true)
def weight (x:Bits I):ℕ:=(support x).card

theorem strict {x a:Bits I}(inc:Sub x a)(ne:x≠a):weight x<weight a:=by
  have subset:support x⊆support a:=by
    intro i hi;exact mem_filter.mpr ⟨mem_univ _,inc i (mem_filter.mp hi).2⟩
  have diff:support x≠support a:=by
    intro eq;apply ne;funext i;apply Bool.eq_iff_iff.mpr
    have t: (i∈support x) ↔ (i∈support a):=eq ▸ Iff.rfl
    simpa [support] using t
  exact card_lt_card (subset.ssubset_of_ne diff)

def sorted (I:Type)[Fintype I]:List (Bits I):=
  (List.ofFn (Fintype.equivFin (Bits I)).symm).mergeSort (fun x y=>decide (weight x≤weight y))

theorem ordering (I:Type)[Fintype I]:(sorted I).Nodup ∧ (∀x,x∈sorted I) ∧
    (sorted I).Pairwise (fun x y=>weight x≤weight y):=by
  let data:=List.ofFn (Fintype.equivFin (Bits I)).symm
  let cmp (a b:Bits I):=decide (weight a≤weight b)
  have perm:List.Perm (sorted I) data:=List.mergeSort_perm _ _
  have trans_:∀a b c,cmp a b→cmp b c→cmp a c:=fun _ _ _ x y=>decide_eq_true ((of_decide_eq_true x).trans (of_decide_eq_true y))
  have total:∀a b,cmp a b || cmp b a:=by intro a b;simp [cmp,le_total]
  refine ⟨perm.nodup_iff.mpr (List.nodup_ofFn.mpr (Fintype.equivFin _).symm.injective),?_,?_⟩
  · intro x;apply perm.mem_iff.mpr;exact List.mem_ofFn.mpr ⟨(Fintype.equivFin _) x,Equiv.symm_apply_apply _ _⟩
  · simpa only [cmp,decide_eq_true_eq] using List.sorted_mergeSort (le:=cmp) trans_ total data

theorem triangular (R:Type)[CommRing R](i j:Fin (sorted I).length)(ij:i<j):
    Z I R ((sorted I).get i) ((sorted I).get j)=0 ∧
    U I R ((sorted I).get i) ((sorted I).get j)=0:=by
  have sorted_:=ordering I
  have lt:=List.pairwise_iff_get.mp sorted_.2.2 i j ij
  have ne:(sorted I).get j≠(sorted I).get i:=fun eq=>ij.ne (sorted_.1.get_inj_iff.mp eq.symm)
  have no:¬Sub ((sorted I).get j) ((sorted I).get i):=fun h=>Nat.not_lt_of_ge lt (strict h ne)
  have eq:=entries (R:=R) ((sorted I).get i) ((sorted I).get j);simpa only [if_neg no] using eq

theorem diagonal (R:Type)[CommRing R](b:Bits I):Z I R b b=1 ∧ U I R b b=1:=by
  have self:Sub b b:=fun _=>id
  have z:gap b b=0:=by unfold gap;simp
  simpa only [if_pos self,z,pow_zero] using entries (R:=R) b b

#print axioms ordering
#print axioms triangular
#print axioms diagonal
end
end Paper7.PermissionZetaOrder
