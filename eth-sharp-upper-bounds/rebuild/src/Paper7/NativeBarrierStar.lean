import Paper7.NativeBarrierUnary

/-! One genuine arbitrary-arity column, and independently pinned unary
columns on all remaining real wires. No summation multiplicity is lost. -/
namespace Paper7.NativeBarrier
open NativeNetwork NativePackets Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)

def star:Net R where
  E:=I⊕J
  V:=I⊕J
  W:=Unit⊕J
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=id
  right:=Sum.elim (fun _=>.inl ()) Sum.inr
  lval e x:=row e (x e)
  rval w x:=match w with
    | .inl _=>T (fun i=>x (.inl i))
    | .inr j=>if x (.inr j)=pin j then 1 else 0
  llocal e x y same:=congrArg (row e) (same e rfl)
  rlocal w x y same:=by
    cases w with
    | inl u=>exact congrArg T (funext (fun i=>same (.inl i) (congrArg Sum.inl (Subsingleton.elim _ _))))
    | inr j=>dsimp;rw [same (.inr j) rfl]

def filled (x:I→Bool):I⊕J→Bool:=Sum.elim x pin

theorem column (x:I⊕J→Bool):
    (∏w,(star T row pin).rval w x)=T (fun i=>x (.inl i))*(if (fun j=>x (.inr j))=pin then 1 else 0):=by
  classical
  change (∏w:Unit⊕J,match w with
    | .inl _=>T (fun i=>x (.inl i))
    | .inr j=>if x (.inr j)=pin j then 1 else 0)=_
  rw [Fintype.prod_sum_type,Fintype.prod_unique]
  congr 1
  by_cases same:(fun j=>x (.inr j))=pin
  · rw [if_pos same];apply prod_eq_one;intro j _
    change (if x (.inr j)=pin j then (1:R) else 0)=1
    rw [congrFun same j,if_pos rfl]
  · rw [if_neg same]
    obtain ⟨j,bad⟩:∃j,x (.inr j)≠pin j:=by
      by_contra! all;exact same (funext all)
    exact prod_eq_zero (mem_univ j) (if_neg bad)

theorem collapse (f:(I⊕J→Bool)→R):
    (∑x:I⊕J→Bool,(∏w,(star T row pin).rval w x)*f x)=
      ∑x:I→Bool,T x*f (filled pin x):=by
  classical
  rw [←(Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp]
  simp only [column]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑y:J→Bool,(T x*(if y=pin then 1 else 0))*f (Sum.elim x y))=_
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rfl

theorem star_value:
    contraction (star T row pin)=
      ∑x:I→Bool,T x*(∏i,row (.inl i) (x i))*(∏j,row (.inr j) (pin j)):=by
  classical
  unfold contraction
  have reorder:(∑x:(star T row pin).E→Bool,(∏v,(star T row pin).lval v x)*∏w,(star T row pin).rval w x)=
      ∑x:I⊕J→Bool,(∏w,(star T row pin).rval w x)*(∏e,row e (x e)):=by
    apply sum_congr
    · ext x;simp
    · intro x _;exact mul_comm _ _
  rw [reorder,collapse]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum_type]
  simp only [filled,Sum.elim_inl,Sum.elim_inr]
  ring

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.collapse
#print axioms Paper7.NativeBarrier.star_value
