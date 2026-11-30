import Paper7.AlgebraPermissionRightPortNumber

/-! The printed names give all physical wires exactly once, including
every vacant copy and both ends of each negative singleton. -/
namespace Paper7.PermissionRightWireOrder
open SourceSeats PermissionUniversalSeats PermissionRightPageNumber PermissionRightPortNumber
open scoped Classical
noncomputable section
variable {k b h:ℕ} (room:2*h≤C b)
local notation "γ" => zero_ k
local notation "a" => PermissionRightPageNumber.assign b h room
local notation "W" => Wires γ a
theorem bound (z:W):row room z<count k b:=by
  let total:=A k*A k*C b
  have pos:0<A k:=Nat.pow_pos (by decide)
  have enough:2*h≤total:=room.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos))
  have K:2*h*L k≤total*L k:=Nat.mul_le_mul_right _ enough
  have dim:=width k
  have lo:4*h≤2*h*L k:=by have:=Nat.mul_le_mul_left (2*h) dim.1;omega
  change row room z<total*L k
  rcases z with ⟨e,s⟩|⟨e|⟨⟨e,t⟩,j⟩|⟨v,j,t⟩,s⟩
  · change 2*e.val+s.toNat<_;have:=e.isLt;have:=details s;omega
  · change 2*h+(2*e.val+s.toNat)<_;have:=e.isLt;have:=details s;omega
  · let D:=L k-2;let p:=2*e.val+t.toNat;let u:=2*j.val+s.toNat
    have hp:p<2*h:=by have:=e.isLt;have:=details t;dsimp [p];omega
    have hu:u<D:=by have:=j.isLt;have:=details s;dsimp [u,D];omega
    have bound:=product_bound hp hu
    have eq:2*h*L k=2*h*D+4*h:=by
      calc
        2*h*L k=2*h*(D+2):=congrArg (2*h*·) (by dsimp [D];omega)
        _=2*h*D+4*h:=by ring
    change 4*h+p*D+u<_;omega
  · apply product_bound (pageEquiv k b v.val).isLt
    have:=j.isLt;have:=t.isLt;have:=details s;unfold L;rw [pow_add];norm_num;omega

def index (z:W):Fin (count k b):=⟨row room z,bound room z⟩
theorem distinct:Function.Injective (index (k:=k) room):=by
  intro u v same;apply (positions γ a).injective;apply (seatEquiv k b).injective;apply Fin.ext
  rw [←mapped,←mapped];exact congrArg (serial h (A k) (C b) (L k)) (congrArg Fin.val same)
def order:W≃Fin (count k b):=Equiv.ofBijective (index room)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨distinct room,Fintype.card_congr ((positions γ a).trans (seatEquiv k b))⟩)

theorem all_ (r:ℕ) (live:r<count k b):
    serial h (A k) (C b) (L k) r=(seatEquiv k b (positions γ a ((order room).symm ⟨r,live⟩))).val:=by
  have eq:row room ((order room).symm ⟨r,live⟩)=r:=congrArg Fin.val ((order room).apply_symm_apply ⟨r,live⟩)
  exact (congrArg (serial h (A k) (C b) (L k)) eq).symm.trans (mapped room _)

#print axioms all_
end
end Paper7.PermissionRightWireOrder
