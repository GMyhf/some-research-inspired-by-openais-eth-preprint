import Paper7.NativeBarrierHardPinBuckets
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace Paper7.NativeHardPins.Sparse
open DefinitionalCNF
open scoped BigOperators
def flatOwners (F:CNF V):List V:=F.flatten.map Prod.fst

theorem flat_length (F:CNF V):(flatOwners F).length=size F:=by
  rw [flatOwners,List.length_map,List.length_flatten,size,←List.sum_ofFn];exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length).symm

theorem row_start (F:CNF V) (c:Fin F.length):
    ((F.map List.length).take c.val).sum=∑i:Fin c.val,F[i.castLE c.isLt.le].length:=by
  have slice_:(F.map List.length).take c.val=List.ofFn (fun i:Fin c.val=>F[i.castLE c.isLt.le].length):=by
    apply List.ext_getElem
    · simp
    · intro i h h';simp
  rw [slice_,List.sum_ofFn]

theorem flat_at (F:CNF V) (p:CNFCloning.Position F):
    (flatOwners F).get ⟨(order F p).val,by rw [flat_length];exact (order F p).isLt⟩=CNFCloning.owner F p:=by
  obtain ⟨c,j⟩:=p
  have block:=List.drop_take_succ_flatten_eq_getElem F c.val c.isLt
  let low:=((F.map List.length).take c.val).sum
  let hi:=((F.map List.length).take (c.val+1)).sum
  have b:(F.flatten.take hi).drop low=F[c]:=block
  have m:j.val<((F.flatten.take hi).drop low).length:=by rw [b];exact j.isLt
  have value:((F.flatten.take hi).drop low)[j.val]=F[c][j]:=by have val:=congrArg (fun l:List (V×Bool)=>l[j.val]?) b;simpa only [List.getElem?_eq_getElem m,List.getElem?_eq_getElem j.isLt,Option.some.injEq] using val
  have index_:(order F ⟨c,j⟩).val=low+j.val:=(finSigmaFinEquiv_apply (n:=fun i:Fin F.length=>F[i].length) ⟨c,j⟩).trans (congrArg (·+j.val) (row_start F c).symm)
  have addr:(order F ⟨c,j⟩).val<(flatOwners F).length:=by rw [flat_length];exact (order F ⟨c,j⟩).isLt
  change (F.flatten.map Prod.fst)[(order F ⟨c,j⟩).val]'addr=_
  simp only [List.getElem_map];simp only [List.getElem_drop,List.getElem_take] at value
  simp_rw [index_];exact congrArg Prod.fst value

theorem sequential (F:CNF V) (n:Fin (size F)):
    (flatOwners F).get ⟨n.val,by rw [flat_length];exact n.isLt⟩=addressOwner F n:=by
  obtain ⟨p,rfl⟩:∃p,order F p=n:=(order F).surjective n
  rw [flat_at];simp [addressOwner]

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.sequential

