import Paper7.PermissionOrderedClonePaths
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Count the physical predecessor endpoints of the implication
chains. Each chronological update consumes its previous tip exactly
once and contributes one new tip. -/
namespace Paper7.PermissionOrderedCloneBalance
open Finset PermissionOrderedClonePaths
open scoped Classical BigOperators
variable (o:Fin h→Fin n) (w:Site n h→ℕ)
def sourceAt (j:ℕ):ℕ:=if hj:j<h then w (tip o (o ⟨j,hj⟩) j) else 0
def leafAt (j:ℕ):ℕ:=if hj:j<h then w (leaf ⟨j,hj⟩) else 0
theorem replace_ (i:Fin h):
    (∑v,w (tip o v (i.val+1)))+w (tip o (o i) i.val)=
    (∑v,w (tip o v i.val))+w (leaf i):=by
  let S:=(univ:Finset (Fin n)).erase (o i)
  have off (v:Fin n) (hv:v∈S):tip o v (i.val+1)=tip o v i.val:=by
    have ne:v≠o i:=(mem_erase.mp hv).1;rw [tip,dif_pos i.isLt,if_neg ne.symm]
  have same:(∑v∈S,w (tip o v (i.val+1)))=∑v∈S,w (tip o v i.val):=
    sum_congr rfl (fun v hv=>congrArg w (off v hv))
  have left_:=sum_erase_add univ (fun v=>w (tip o v (i.val+1))) (mem_univ (o i))
  have right_:=sum_erase_add univ (fun v=>w (tip o v i.val)) (mem_univ (o i))
  rw [←left_,←right_]
  dsimp only;rw [latest]
  change (∑v∈S,w (tip o v (i.val+1)))+_+_=(∑v∈S,w (tip o v i.val))+_+_
  rw [same];omega
theorem balance (q:ℕ) (hq:q≤h):
    (∑j∈range q,sourceAt o w j)+(∑v,w (tip o v q))=
    (∑v,w (anchor v))+(∑j∈range q,leafAt w j):=by
  induction q with
  | zero=>simp [tip]
  | succ q ih=>
    have high:q<h:=hq
    rw [sum_range_succ,sum_range_succ,sourceAt,leafAt,dif_pos high,dif_pos high]
    have a:=replace_ o w ⟨q,hq⟩
    change (∑v,w (tip o v (q+1)))+w (tip o (o ⟨q,high⟩) q)=(∑v,w (tip o v q))+w (leaf ⟨q,high⟩) at a
    have b:=ih high.le;omega
theorem whole:
    (∑i:Fin h,w (tip o (o i) i.val))+(∑v,w (tip o v h))=
    (∑v,w (anchor v))+(∑i:Fin h,w (leaf i)):=by
  have b:=balance o w h le_rfl
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at b
  simpa only [sourceAt,leafAt,dif_pos (Fin.isLt _)] using b

#print axioms whole
end Paper7.PermissionOrderedCloneBalance
