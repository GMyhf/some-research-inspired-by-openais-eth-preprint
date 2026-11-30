import Paper7.PermissionFixedPhaseBytes
import Paper7.PermissionFixedGateNumbers

/-! The newest-first wire table is printed in chronological clause order.
The predecessor bound here is at the actual record, before later gates. -/
namespace Paper7.PermissionFixedGateScan
open SharedCircuit CircuitEncoding DefinitionalCNF PermissionFixedGateNumbers PermissionFixedPhaseBytes PermissionDiagonalOrder
open CircuitLanguages.Preparation CountCompiler.GateCNF ExplicitGate PermissionExposedWriteLoop
theorem mass_group (w i:ℕ) (o:Record):total (group_ w i o)=12:=rfl
theorem mass {w n:ℕ} (p:Program (Op (Fin w)) n) (r:ℕ):total (body_ w p r)=12*n:=by
  induction p generalizing r with
  | empty=>rfl
  | @push k p g ih=>
    have add (a b:CNF ℕ):total (a++b)=total a+total b:=by simp [total]
    change total (_++_)=_;rw [add,ih,mass_group,Nat.mul_succ]
def groupAt {w n:ℕ} (p:Program (Op (Fin w)) n) (r b h e j:ℕ):List Bool:=
  if hj:j<n then
    let i:=n-1-j
    rows_ b (stamp h (e+12*j) (group_ w (r+i) ((records p)[i]'(by rw [record_count];dsimp [i];omega))))
  else []
theorem allGroups {w n:ℕ} (p:Program (Op (Fin w)) n) (r b h e:ℕ):
    rows_ b (stamp h e (body_ w p r))=tape (groupAt p r b h e) n:=by
  induction p generalizing r with
  | empty=>rfl
  | @push k p g ih=>
    rw [body_,stamp_shift,mass,show ∀a b':CNF ℕ,rows_ b (a++b')=rows_ b a++rows_ b b' from fun _ _=>List.flatMap_append,ih,extend_]
    have eq:∀j<k,groupAt p (r+1) b h e j=groupAt (p.push g) r b h e j:=by
      intro j hj
      have idx:k+1-1-j=k-1-j+1:=by omega
      simp only [groupAt,dif_pos hj,dif_pos (show j<k+1 by omega),idx,records,List.getElem_cons_succ]
      rw [show r+1+(k-1-j)=r+(k-1-j+1) by omega]
    have pre:tape (groupAt p (r+1) b h e) k=tape (groupAt (p.push g) r b h e) k:=by
      apply List.flatMap_congr;intro j hj;rw [eq j (List.mem_range.mp hj)]
    rw [pre];congr 1
    simp only [groupAt,dif_pos (Nat.lt_succ_self k),Nat.add_sub_cancel,Nat.sub_self,records,List.getElem_cons_zero,Nat.add_zero]

theorem pointers_ {w n:ℕ} (hw:0<w) (p:Program (Op (Fin w)) n) (i:ℕ) (hi:i<n):
    let o:=(records p)[i]'(by rwa [record_count]);o.x<w+(n-1-i) ∧ o.y<w+(n-1-i):=by
  induction p generalizing i with
  | empty=>omega
  | @push k p g ih=>
    cases i with
    | zero=>
      have h0:0<w+k:=by omega
      cases g with
      | constant=>exact ⟨h0,h0⟩
      | unary _ a=>exact ⟨Code.address_lt a,h0⟩
      | binary _ a b=>exact ⟨Code.address_lt a,Code.address_lt b⟩
    | succ j=>
      have old:=ih j (by omega)
      dsimp only [records,List.getElem_cons_succ];dsimp only at old
      rw [show k+1-1-(j+1)=k-1-j by omega];exact old
theorem within (w g i x:ℕ) (hi:i<g) (hx:x<w+(g-1-i)):path w i x<w+g:=by
  unfold path;split <;>omega
#print axioms allGroups
#print axioms pointers_
end Paper7.PermissionFixedGateScan
