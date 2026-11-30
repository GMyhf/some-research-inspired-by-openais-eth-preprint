import Paper7.AlgebraPermissionUniversalBundleTensor

/-! Push local spin sums out to their two terminal bits. An arbitrary
globally coupled old core weight is retained throughout the operation. -/
namespace Paper7.PermissionUniversalBoundarySum
open Finset PermissionUniversalBundleTensor PermissionUniversalPath
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {I X Y R:Type} [Fintype I] [Fintype X] [Fintype Y] [CommRing R]

theorem push (g:X→Y) (v:X→R) (F:(I→Y)→R):
    (∑x:I→X,F (g∘x)*∏i,v (x i))=
    ∑y:I→Y,F y*∏_i:I,∑z:X,if g z=y _i then v z else 0:=by
  classical
  calc
    _=∑x:I→X,∑y:I→Y,if y=g∘x then F y*∏i,v (x i) else 0:=by simp
    _=_:=by
      rw [sum_comm];apply sum_congr rfl;intro y _
      rw [Fintype.prod_sum,mul_sum];apply sum_congr rfl;intro x _
      by_cases h:y=g∘x
      · subst y; simp
      · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
        have zero:(∏j:I,if g (x j)=y j then v (x j) else 0)=0:=prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi))
        rw [if_neg h,zero,mul_zero]

theorem kernel (c:ℕ) (u:Bool×Bool):
    (∑z:Wires (2*c),if boundary (2*c) (onOld (2*c) z)=u then localValue c z else 0)=
      19^c*(mat^(2*c+1)) u.1 u.2:=by
  have h:=response c (fun v=>if v=u then 1 else 0)
  simpa [ite_mul] using h

theorem all_bundles (c:ℕ) (F:(I→Bool×Bool)→ℤ):
    (∑x:I→Wires (2*c),F (fun i=>boundary (2*c) (onOld (2*c) (x i)))*∏i,localValue c (x i))=
    19^(c*Fintype.card I)*(∑z:I→Bool×Bool,F z*∏i,(mat^(2*c+1)) (z i).1 (z i).2):=by
  let g (z:Wires (2*c)):=boundary (2*c) (onOld (2*c) z)
  change (∑x:I→Wires (2*c),F (g∘x)*∏i,localValue c (x i))=_
  rw [push g (localValue c) F,mul_sum]
  apply sum_congr rfl;intro z _
  calc _=F z*∏i:I,(19^c*(mat^(2*c+1)) (z i).1 (z i).2):=by
         apply congrArg (F z*·);apply prod_congr rfl;intro i _
         apply Eq.trans _ (kernel c (z i));apply sum_congr rfl;intro x _
         by_cases eq:boundary (2*c) (onOld (2*c) x)=z i <;> simp [g,eq]
       _=_:=by rw [prod_mul_distrib];simp only [prod_const,card_univ,←pow_mul];ring

#print axioms push
#print axioms all_bundles
end Paper7.PermissionUniversalBoundarySum
