import Paper7.SampleCurveSemantics
import Paper7.SampleCurveDenominator

/-! The conductor of an arbitrary scalar word promise, with the sharp finite
number of other points in each residue class of its whole input word. -/

namespace Paper7.SampleCurve

open Finset
open FinitePrecision PromisePrecision

theorem separate (S : Finset ℕ) : DistinctRows (raw S) := by
  intro x y hxy
  exact ⟨(),fun he => hxy (Subtype.ext (Nat.cast_injective (R:=ℤ) he))⟩

private def other (S : Finset ℕ) (x:S) : {y:S // y≠x} ≃ ↥(S.erase x.val) where
  toFun y := ⟨y.val.val,mem_erase.mpr ⟨fun h => y.property (Subtype.ext h),y.val.property⟩⟩
  invFun y := ⟨⟨y.val,(mem_erase.mp y.property).2⟩,fun h => (mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem depth_le (S : Finset ℕ) (x:S) :
    pointDepth (raw S) (separate S) x ≤ (denominator S x.val).natAbs.factorization 2 := by
  classical
  have hgap {y : {y:S // y≠x}} : raw S () x≠raw S () y.val := by
    exact fun he => y.property.symm (Subtype.ext (Nat.cast_injective (R:=ℤ) he))
  have cmp := sum_le_sum (s:=univ) fun (y:{y:S // y≠x}) _ =>
    gapOrder_min (raw S) (separate S) x y.val y.property.symm () hgap
  refine cmp.trans_eq ?_
  let g (z:ℕ) := (gap x.val z).factorization 2
  calc
    _ = ∑ y : ↥(S.erase x.val), g y.val := (other S x).sum_comp (fun y => g y.val)
    _ = ∑ y ∈ S.erase x.val,g y := sum_coe_sort _ _
    _ = _ := by
      have hprod : (denominator S x.val).natAbs = ∏y ∈ S.erase x.val, gap x.val y :=
        map_prod Int.natAbsHom _ _
      rw [hprod,Nat.factorization_prod_apply]
      intro y hy
      exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hy).1.symm))

private theorem word_quotient (w v : ℕ) (hv : v≤w) : (2^w-1)/2^v=2^(w-v)-1 := by
  let b : ℕ := 2^(w-v)
  let q : ℕ := 2^v
  have hb : 0<b := Nat.two_pow_pos _
  have hq : 0<q := Nat.two_pow_pos _
  have prod : 2^w=b*q := by dsimp only [b,q];rw [←pow_add,Nat.sub_add_cancel hv]
  change (2^w-1)/q=b-1
  rw [prod]
  apply Nat.div_eq_of_lt_le
  · have := Nat.sub_mul b 1 q
    simp only [one_mul] at this
    omega
  · rw [Nat.sub_add_cancel hb]
    exact Nat.sub_lt (Nat.mul_pos hb hq) (by decide)

def wordBound (w k : ℕ) := ∑v ∈ Ico 1 w,min k (2^(w-v)-1)

theorem word_layers (w k : ℕ) : price (2^w-1) (2^w-1) k=wordBound w k := by
  let m := 2^w-1
  have fit : w ≤ m+1 := by dsimp only [m];have := w.lt_two_pow_self;omega
  have sub : Ico 1 w ⊆ Ico 1 (m+1) := fun _ h => mem_Ico.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le fit⟩
  have eqn := sum_subset (f:=fun v=>min k (m/2^v)) sub (by
    intro v hv hv'
    have high : w≤v := by have := (mem_Ico.mp hv).1;by_contra! e;exact hv' (mem_Ico.mpr ⟨this,e⟩)
    have large : m<2^v := by
      have := Nat.pow_le_pow_right (by decide : 0<2) high
      dsimp only [m]
      have := Nat.two_pow_pos w
      omega
    simp [Nat.div_eq_of_lt large])
  unfold price wordBound
  rw [←eqn]
  exact sum_congr rfl fun v hv => congrArg (min k) (word_quotient w v (mem_Ico.mp hv).2.le)

/-- Formula (9) for the conductor C chosen by the original arbitrary-promise algorithm. -/
theorem word_conductor {S : Finset ℕ} {w : ℕ} (fit : S⊆range (2^w)) :
    conductorBound (raw S) (separate S) ≤ wordBound w (S.card-1) := by
  rw [←word_layers]
  apply Finset.sup_le
  intro x _
  have hb (y : ℕ) (hy : y∈S) : y ≤ 2^w-1 := by have := mem_range.mp (fit hy);omega
  exact (depth_le S x).trans (denominator_le x.property hb)

#print axioms word_conductor

end Paper7.SampleCurve
