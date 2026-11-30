import Paper7.GlobalParityPublicArcNames
import Paper7.GlobalParityOrderedPermissions

/-! Permission declarations are grouped by compact source arc. The
negative pin is first and the original positive copies follow, in their
own order. Input signs retain their original uncompressed matrix address. -/
namespace Paper7.GlobalParityPermissionNumbers
open OrdinaryPermissions PermanentEncoding HCSwitch GlobalParityPublicArcNames
def parts (E:Type) (K:ℕ):Pin E K≃E×Fin (K+1) where
  toFun:=Sum.elim (fun e=>(e,0)) (fun p=>(p.1,p.2.succ))
  invFun p:=Fin.cases (.inl p.1) (fun j=>.inr (p.1,j)) p.2
  left_inv p:=by rcases p with a|⟨a,j⟩ <;>rfl
  right_inv p:=by rcases p with ⟨e,j⟩;refine Fin.cases rfl (fun i=>rfl) j
def ids (d K:ℕ):Pin (Edge (loopless (d+1))) K≃Fin (((d+1)*d)*(K+1)):=
  ((parts _ K).trans ((number d).prodCongr (Equiv.refl _))).trans finProdFinEquiv
def pin (e:E) (j:Fin (K+1)):Pin E K:=(parts E K).symm (e,j)
theorem split_ (e:E) (j:Fin (K+1)):(parts E K) (pin e j)=(e,j):=Equiv.apply_symm_apply .. 
theorem target (e:E) (j:Fin (K+1)):arc (pin e j)=e:=by refine Fin.cases rfl (fun _=>rfl) j
theorem direction (e:E) (j:Fin (K+1)):wanted (pin e j)=decide (0<j.val):=by
  refine Fin.cases rfl (fun i=>?_) j
  change true=decide (0 < i.val+1);simp
theorem address (d K:ℕ) (e:Edge (loopless (d+1))) (j:Fin (K+1)):
    (ids d K (pin e j)).val=(number d e).val*(K+1)+j.val:=by
  change ((parts _ K (pin e j)).2.val+(K+1)*(number d (parts _ K (pin e j)).1).val)=_
  rw [split_];ring
theorem cell (d K:ℕ) (e:Edge (loopless (d+1))) (j:Fin (K+1)):
    GlobalParityPermissionOffsets.offset (pin e j)=(e.val.1.val*(d+1)+e.val.2.val)*(K+1)+j.val:=by
  refine Fin.cases rfl (fun _=>rfl) j
def whole (u:V≃Fin n) (d K:ℕ):(V⊕Pin (Edge (loopless (d+1))) K)≃Fin (n+((d+1)*d)*(K+1)):=
  (u.sumCongr (ids d K)).trans finSumFinEquiv
theorem old_ (u:V≃Fin n) (d K:ℕ) (v:V):(whole u d K (.inl v)).val=(u v).val:=rfl
theorem fresh_ (u:V≃Fin n) (d K:ℕ) (e:Edge (loopless (d+1))) (j:Fin (K+1)):
    (whole u d K (.inr (pin e j))).val=n+(number d e).val*(K+1)+j.val:=by
  change n+(ids d K (pin e j)).val=_;rw [address,Nat.add_assoc]
#print axioms address
#print axioms cell
end Paper7.GlobalParityPermissionNumbers

