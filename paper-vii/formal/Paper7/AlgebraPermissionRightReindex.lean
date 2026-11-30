import Paper7.AlgebraPermissionRightDensePorts

/-! Full port semantics under the original CNF's chronological occurrence
bijection. Both endpoints of each negative unit keep a common component
name when replacing a numeric occurrence by its actual source record. -/
namespace Paper7.PermissionRightReindex
open SourceSeats PermissionUniversalSeats PermissionRightPageNumber PermissionRightPortNumber
noncomputable section
variable {E:Type} {h k b:ℕ} (e:E≃Fin h) (room:2*h≤C b)
local notation "a" => PermissionRightPageNumber.assign b h room
local notation "γ" => zero_ k
def copies:E×Bool↪Copies b:=(Equiv.prodCongr e (Equiv.refl _)).toEmbedding.trans a
theorem ranges:Set.range (PermissionUniversalSeats.page γ (copies e room))=Set.range (PermissionUniversalSeats.page γ a):=by
  ext p;constructor
  · rintro ⟨⟨i,s⟩,rfl⟩;exact ⟨(e i,s),rfl⟩
  · rintro ⟨⟨j,s⟩,rfl⟩;refine ⟨(e.symm j,s),?_⟩
    change ((γ,γ),a (e (e.symm j),s))=((γ,γ),a (j,s));rw [Equiv.apply_symm_apply]
def free:Vac γ (copies e room)≃Vac γ a where
  toFun x:=⟨x.val,by rw [←ranges (k:=k) e room];exact x.property⟩
  invFun x:=⟨x.val,by rw [ranges (k:=k) e room];exact x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
def components:Units γ (copies e room)≃Units γ a:=
  Equiv.sumCongr e (Equiv.sumCongr (Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _))
    (Equiv.prodCongr (free e room) (Equiv.refl _)))
def wires:Wires γ (copies e room)≃Wires γ a:=Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _))
  (Equiv.prodCongr (components e room) (Equiv.refl _))
theorem places (z:Wires γ (copies e room)):
    positions γ a (wires e room z)=positions γ (copies e room) z:=by
  rcases z with ⟨i,s⟩|⟨i|⟨⟨i,t⟩,j⟩|⟨v,j,t⟩,s⟩
  · rfl
  · rfl
  · rfl
  · cases s <;>rfl

def order:Wires γ (copies e room)≃Fin (count k b):=(wires e room).trans (PermissionRightWireOrder.order room)
theorem actual (z:Wires γ (copies e room)):
    PermissionRightDensePorts.location (k:=k) room (order e room z).val=
    PermissionBareSegmentAddress.addr (positions γ (copies e room) z):=by
  let g:=PermissionRightWireOrder.order (k:=k) room
  let u:=wires e room z
  have eq:g.symm (g u)=u:=g.symm_apply_apply _
  rw [PermissionRightDensePorts.location,dif_pos (order e room z).isLt]
  change PermissionBareSegmentAddress.addr (positions γ a (g.symm (g u)))=_
  rw [eq,places]

#print axioms actual
end
end Paper7.PermissionRightReindex
