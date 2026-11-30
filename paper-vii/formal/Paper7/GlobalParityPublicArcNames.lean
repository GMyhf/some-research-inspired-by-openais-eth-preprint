import Paper7.GlobalParityVerifierFile
import Paper7.GlobalParityOriginalPermissionFile

/-! Compact ordinal names for all actual directed arcs of the complete
loopless host, followed by the original vertex-clock bits and chronological
gate results. The diagonal consumes no free Boolean declaration. -/
namespace Paper7.GlobalParityPublicArcNames
open PermanentEncoding HCSwitch GlobalParityTruthClauses GlobalParityVerifierFile
open HamiltonianVerifier
def slot (i j:ℕ):ℕ:=if j < i then j else j-1
def col (i t:ℕ):ℕ:=if t < i then t else t+1
theorem col_slot {i j:ℕ} (ne:i≠j):col i (slot i j)=j:=by unfold col slot;split_ifs <;>omega
theorem slot_col (i t:ℕ):slot i (col i t)=t:=by unfold slot col;split_ifs <;>omega
def pair_ (d:ℕ):Edge (loopless (d+1))≃Fin (d+1)×Fin d where
  toFun e:=(e.val.1,⟨slot e.val.1.val e.val.2.val,by
    have ne:e.val.1≠e.val.2:=of_decide_eq_true e.property
    have n:e.val.1.val≠e.val.2.val:=fun h=>ne (Fin.ext h)
    have i:=e.val.1.isLt;have j:=e.val.2.isLt;unfold slot;split <;>omega⟩)
  invFun x:=⟨(x.1,⟨col x.1.val x.2.val,by have:=x.1.isLt;have:=x.2.isLt;unfold col;split <;>omega⟩),by
    apply decide_eq_true;intro eq;have h:=congrArg Fin.val eq;change x.1.val=col x.1.val x.2.val at h;unfold col at h;split at h <;>omega⟩
  left_inv e:=by
    apply Subtype.ext;refine Prod.ext ?_ ?_; · rfl
    apply Fin.ext
    exact col_slot (fun h=>(of_decide_eq_true e.property) (Fin.ext h))
  right_inv x:=by
    refine Prod.ext ?_ ?_; · rfl
    apply Fin.ext;exact slot_col .. 
def number (d:ℕ):Edge (loopless (d+1))≃Fin ((d+1)*d):=(pair_ d).trans finProdFinEquiv
theorem index_ (e:Edge (loopless (d+1))):(number d e).val=e.val.1.val*d+slot e.val.1.val e.val.2.val:=by
  change slot e.val.1.val e.val.2.val+d*e.val.1.val=_;ring
def input (d k:ℕ):Input (Edge (loopless (d+1))) (d+1) k≃Fin ((d+1)*d+(d+1)*k):=
  ((number d).sumCongr finProdFinEquiv).trans finSumFinEquiv
theorem edge_id (e:Edge (loopless (d+1))):(input d k (.inl e)).val=e.val.1.val*d+slot e.val.1.val e.val.2.val:=index_ e
theorem bit_id (v:Fin (d+1)) (i:Fin k):(input d k (.inr (v,i))).val=(d+1)*d+v.val*k+i.val:=by
  change (d+1)*d+(i.val+k*v.val)=_;ring
def all_ (i:I≃Fin m) (n:ℕ):(I⊕Fin n)≃Fin (m+n):=(i.sumCongr (Fin.revPerm (n:=n))).trans finSumFinEquiv
theorem old_ (i:I≃Fin m) (v:I):(all_ i n (.inl v)).val=(i v).val:=rfl
theorem gate (i:I≃Fin m) (j:Fin n):(all_ i n (.inr j)).val=m+previous n j:=by
  change m+(n-(j.val+1))=_;unfold previous;omega
#print axioms edge_id
#print axioms gate
end Paper7.GlobalParityPublicArcNames
