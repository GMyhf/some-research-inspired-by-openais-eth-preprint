import Paper7.NativeAKSCyclic

namespace Paper7.NativeAKS
open scoped BigOperators

def cyclicIndex (r k i:ℕ):ℕ:=if i≤k then k-i else k+r-i

theorem cyclicIndex_bound (r k i:ℕ) (kr:k<r) (ir:i<r):cyclicIndex r k i<r:=by
  unfold cyclicIndex
  split_ifs <;> omega

theorem cyclicIndex_cast (r k i:ℕ) (ir:i<r):
    (cyclicIndex r k i:ZMod r)=(k:ZMod r)-(i:ZMod r):=by
  unfold cyclicIndex
  split_ifs with order
  · exact Nat.cast_sub order
  · rw [Nat.cast_sub (by omega:i≤k+r),Nat.cast_add,ZMod.natCast_self,add_zero]

def residueEquiv (r:ℕ) [NeZero r]:Fin r≃ZMod r where
  toFun i:=(i.val:ZMod r)
  invFun z:=⟨z.val,z.val_lt⟩
  left_inv i:=Fin.ext (by simp only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv z:=ZMod.natCast_zmod_val z

theorem cyclic_mul (n r:ℕ) [NeZero r] (x y:Cyclic n r) (k:ℕ):
    (x*y) (k:ZMod r)=∑i∈Finset.range r,x (i:ZMod r)*y (cyclicIndex r k i:ZMod r):=by
  classical
  rw [AddMonoidAlgebra.mul_apply_left,Finsupp.sum_fintype _ _ (fun _=>zero_mul _)]
  have transfer: (∑i:Fin r,x (i.val:ZMod r)*y (-(i.val:ZMod r)+(k:ZMod r)))=
      ∑z:ZMod r,x z*y (-z+(k:ZMod r)):=
    (residueEquiv r).sum_comp (fun z=>x z*y (-z+(k:ZMod r)))
  rw [←transfer,Fin.sum_univ_eq_sum_range (fun i:ℕ=>x (i:ZMod r)*y (-(i:ZMod r)+(k:ZMod r)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cyclicIndex_cast r k i (Finset.mem_range.mp hi),sub_eq_add_neg,add_comm (k:ZMod r)]

theorem cyclic_mul_value (n r:ℕ) [NeZero n] [NeZero r] (x y:Cyclic n r) (k:ℕ):
    ((x*y) (k:ZMod r)).val=
      (∑i∈Finset.range r,(x (i:ZMod r)).val*(y (cyclicIndex r k i:ZMod r)).val)%n:=by
  have cast:((∑i∈Finset.range r,(x (i:ZMod r)).val*(y (cyclicIndex r k i:ZMod r)).val:ℕ):ZMod n)=
      (x*y) (k:ZMod r):=by
    rw [cyclic_mul n r x y k]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have values:=congrArg ZMod.val cast
  rw [ZMod.val_natCast] at values
  exact values.symm

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.cyclic_mul_value
