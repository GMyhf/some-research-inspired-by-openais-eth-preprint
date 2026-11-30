import Paper7.AlgebraPermissionRightPageNumber

/-! In the actual file the old pairs come first, followed by the last
seats, the interior negative units and the vacant packets. This gives
a consecutive name for both ends of every printed component. -/
namespace Paper7.PermissionRightPortNumber
open SourceSeats ExposureSeats PermissionUniversalSeats PermissionRightPageNumber
def L (k:ℕ):=2^(k+2)
def count (k b:ℕ):=A k*A k*C b*L k
def seatEquiv (k b:ℕ):Seat (k+2) 64 b≃Fin (count k b):=
  (Equiv.prodCongr (pageEquiv k b) (Equiv.refl _)).trans finProdFinEquiv
theorem seat_ (z:Seat (k+2) 64 b):(seatEquiv k b z).val=num z.1*L k+z.2.val:=by
  change z.2.val+L k*num z.1=_;ac_rfl

def serial (h A C L r:ℕ):ℕ:=
  if r<2*h then r*L else if r<4*h then (r-2*h)*L+(L-1)
  else if r<2*h*L then ((r-4*h)/(L-2))*L+(1+(r-4*h)%(L-2))
  else (if r%L%2=1 then flip_ A C (r/L) else r/L)*L+r%L

variable {k b h:ℕ} (room:2*h≤C b)
local notation "γ" => zero_ k
local notation "a" => PermissionRightPageNumber.assign b h room
local notation "W" => Wires γ a
def row:W→ℕ
  | .inl (e,s)=>2*e.val+s.toNat
  | .inr (.inl e,s)=>2*h+(2*e.val+s.toNat)
  | .inr (.inr (.inl ((e,t),j)),s)=>4*h+(2*e.val+t.toNat)*(L k-2)+(2*j.val+s.toNat)
  | .inr (.inr (.inr (v,(j,t))),s)=>num v.val*L k+(4*j.val+2*t.val+s.toNat)

theorem width (k:ℕ):2≤L k ∧ L k-2=2*(2^(k+1)-1):=by
  have h:=Nat.two_pow_pos (k+1);unfold L;rw [pow_succ 2 (k+1)];omega

theorem split_ (p x n:ℕ) (less:x<n):
    (p*n+x)/n=p ∧ (p*n+x)%n=x:=by
  rw [Nat.mul_comm p n,Nat.mul_add_div (by omega:0<n),Nat.div_eq_of_lt less,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt less];exact ⟨rfl,rfl⟩

theorem product_bound {j u Z D:ℕ} (i:j<Z) (t:u<D):j*D+u<Z*D:=
  (Nat.add_lt_add_left t _).trans_le (by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right D i)

theorem details (s:Bool):s.toNat≤1:=by cases s <;> decide

theorem mapped (z:W):serial h (A k) (C b) (L k) (row room z)=(seatEquiv k b (positions γ a z)).val:=by
  rw [seat_];have dim:=width k
  rcases z with ⟨e,s⟩|⟨e|⟨⟨e,t⟩,j⟩|⟨v,j,t⟩,s⟩
  · have es:2*e.val+s.toNat<2*h:=by have:=e.isLt;have:=details s;omega
    rw [old,reserved];change serial _ _ _ _ (2*e.val+s.toNat)=_*L k+0
    rw [serial,if_pos es,Nat.add_zero]
  · have es:2*e.val+s.toNat<2*h:=by have:=e.isLt;have:=details s;omega
    rw [special,reserved]
    change serial _ _ _ _ (2*h+(2*e.val+s.toNat))=(2*e.val+s.toNat)*L k+(L k-1)
    rw [serial,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · let p:=2*e.val+t.toNat;let u:=2*j.val+s.toNat;let d:=L k-2
    have hp:p<2*h:=by have:=e.isLt;have:=details t;dsimp [p];omega
    have hu:u<d:=by have:=j.isLt;have:=details s;dsimp [u,d];omega
    have r:4*h+p*d+u<2*h*L k:=by
      have short:=product_bound hp hu
      have eq:2*h*L k=2*h*d+4*h:=by
        calc
          2*h*L k=2*h*(d+2):=congrArg (2*h*·) (by dsimp [d];omega)
          _=2*h*d+4*h:=by ring
      omega
    have pos:((positions γ a (.inr (.inr (.inl ((e,t),j)),s))).2).val=1+u:=by
      cases s with
      | false=>change 2*j.val+1=1+(2*j.val+0);omega
      | true=>change 2*j.val+2=1+(2*j.val+1);omega
    have pg:num (positions γ a (.inr (.inr (.inl ((e,t),j)),s))).1=p:=reserved room e t
    change serial _ _ _ _ (4*h+p*d+u)=_
    rw [pos,pg,serial,if_neg (by omega),if_neg (by omega),if_pos r,show 4*h+p*d+u-4*h=p*d+u by omega]
    rw [(split_ p u d hu).1,(split_ p u d hu).2]
  · let p:=num v.val;let x:=4*j.val+2*t.val+s.toNat
    have hp:2*h≤p:=(vacancy room v.val).mp v.property
    have hv:t.val<2:=t.isLt;have hj:=j.isLt;have hs:=details s
    have hx:x<L k:=by dsimp [x,L];rw [pow_add];norm_num;omega
    have r:2*h*L k≤p*L k+x:=(Nat.mul_le_mul_right (L k) hp).trans (Nat.le_add_right ..)
    have lo:4*h≤2*h*L k:=by have:=Nat.mul_le_mul_left (2*h) dim.1;omega
    change serial _ _ _ _ (p*L k+x)=_
    rw [serial,if_neg (by omega),if_neg (by omega),if_neg (by omega),(split_ p x (L k) hx).1,(split_ p x (L k) hx).2]
    cases s with
    | false=>
      have bit:x%2≠1:=by dsimp [x];omega
      rw [if_neg bit];change p*L k+_ =p*L k+(4*j.val+2*t.val);rfl
    | true=>
      have bit:x%2=1:=by dsimp [x];omega
      rw [if_pos bit]
      change flip_ (A k) (C b) p*L k+x=num (flipPage v.val)*L k+(4*j.val+(2*t.val+1))
      rw [flipped];dsimp [x,p];simp only [Nat.add_assoc]

#print axioms mapped
end Paper7.PermissionRightPortNumber
