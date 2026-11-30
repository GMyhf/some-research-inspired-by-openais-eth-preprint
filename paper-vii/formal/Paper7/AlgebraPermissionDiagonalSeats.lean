import Paper7.AlgebraPermissionUniversalSeats
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The two pure-diagonal packet patterns are obtained from one
full-packet bijection. Only the reserved selected packets receive
a cyclic slot rotation. No physical edge is discarded. -/
namespace Paper7.PermissionDiagonalSeats
open SourceSeats ExposureSeats
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E:Type} {k r b:ℕ} (γ:Word (k+2) r)
  (ids:(A⊕U)×Bool ↪ Copies b) (align:(A⊕U)×Bool≃E×Bool)
local notation "X" => A⊕U
abbrev Units:=PermissionUniversalSeats.Units γ ids
abbrev Wires:=(E×Bool)⊕(Units γ ids×Bool)
def page (v:X×Bool):=PermissionUniversalSeats.page γ ids v

def Reserved (p:Page (k+2) r b):Prop:=∃a:A,∃s:Bool,page γ ids (.inl a,s)=p

theorem yes (a:A) (s:Bool):Reserved γ ids (page γ ids (.inl a,s)):=⟨a,s,rfl⟩
theorem no (u:U) (s:Bool):¬Reserved γ ids (page γ ids (.inr u,s)):=by
  rintro ⟨a,t,h⟩
  have pair:((.inl a,t):X×Bool)=(.inr u,s):=ids.injective (congrArg Prod.snd h)
  cases pair

noncomputable def turn (p:Page (k+2) r b):Equiv.Perm (Slot (k+2)):=
  if Reserved γ ids p then finRotate (2^(k+2)) else Equiv.refl _
noncomputable def rotate:Equiv.Perm (Seat (k+2) r b) where
  toFun x:=(x.1,turn γ ids x.1 x.2)
  invFun x:=(x.1,(turn γ ids x.1).symm x.2)
  left_inv x:=Prod.ext rfl ((turn γ ids x.1).symm_apply_apply x.2)
  right_inv x:=Prod.ext rfl ((turn γ ids x.1).apply_symm_apply x.2)

noncomputable def positions:Wires (E:=E) γ ids≃Seat (k+2) r b:=
  (Equiv.sumCongr align.symm (Equiv.refl _)).trans ((PermissionUniversalSeats.positions γ ids).trans (rotate γ ids))

theorem shifted (a:A) (s:Bool) (j:Slot (k+2)):
    rotate γ ids (page γ ids (.inl a,s),j)=(page γ ids (.inl a,s),finRotate (2^(k+2)) j):=by
  simp [rotate,turn,yes]
theorem still (u:U) (s:Bool) (j:Slot (k+2)):
    rotate γ ids (page γ ids (.inr u,s),j)=(page γ ids (.inr u,s),j):=by simp [rotate,turn,no]

theorem vacant (p:PermissionUniversalSeats.Vac γ ids) (j:Slot (k+2)):
    rotate γ ids (p.val,j)=(p.val,j):=by
  have h:¬Reserved γ ids p.val:=by rintro ⟨a,s,h⟩;exact p.property ⟨(.inl a,s),h⟩
  simp [rotate,turn,h]

theorem cell_rotate (p:Page (k+2) r b) (j:Slot (k+2)):cell (rotate γ ids (p,j))=cell (p,j):=by
  by_cases h:Reserved γ ids p
  · obtain ⟨a,s,rfl⟩:=h
    rw [shifted];exact (PermissionUniversalSeats.cell_diag ..).trans (PermissionUniversalSeats.cell_diag ..).symm
  · have still_:rotate γ ids (p,j)=(p,j):=by simp [rotate,turn,h]
    rw [still_]

theorem columns (u:Units γ ids):
    (cell (positions γ ids align (.inr (u,true)))).2=(cell (positions γ ids align (.inr (u,false)))).2:=by
  change (cell (rotate γ ids (PermissionUniversalSeats.positions γ ids (.inr (u,true))))).2=
    (cell (rotate γ ids (PermissionUniversalSeats.positions γ ids (.inr (u,false))))).2
  rw [cell_rotate,cell_rotate]
  exact PermissionUniversalSeats.columns .. 

#print axioms positions
#print axioms cell_rotate
#print axioms columns
end Paper7.PermissionDiagonalSeats
