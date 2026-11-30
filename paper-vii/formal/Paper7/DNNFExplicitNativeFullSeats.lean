import Paper7.DNNFExplicitNativeSeatWords

/-! Both layouts use the same complete physical seat chart. A seat
number records its two full ownership words followed by the actual
copy and within-packet slot. Turning those words at that slot recovers
the literal packet page. -/
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout NativeSeatWords SourceSeats PermissionExposedFirstFit PermissionBareSegmentBits
variable (N:ℕ)
def fullHeight:reserveCount (a N) (NativeLayout.pages N)=4*NativeLayout.capacity N:=by
  change NativeLayout.pages N*4*2^(short N+2)=4*(NativeLayout.pages N*4*2^(short N))
  rw [pow_add];ring

def fullNum:Seat (a N) 64 (NativeLayout.pages N)≃Fin (4*S N):=
  (((rawSeat (a N) (NativeLayout.pages N)).trans (dense (64^a N) (reserveCount (a N) (NativeLayout.pages N)))).trans
    (finCongr (by rw [width_at,fullHeight];unfold S;ring)))

theorem full_value (s:Seat (a N) 64 (NativeLayout.pages N)):
    (fullNum N s).val=((owned s).col*W N+(owned s).row)*(4*NativeLayout.capacity N)+((owned s).copy*T N+(owned s).slot):=by
  let p:=rawSeat (a N) (NativeLayout.pages N) s
  change (dense _ _ p).val=_
  rw [dense_value];change ((owned s).col*(64^a N)+(owned s).row)*reserveCount (a N) (NativeLayout.pages N)+
    ((within (a N) (NativeLayout.pages N)).symm (s.1.2,s.2)).val=_
  rw [compact,width_at,fullHeight];rfl

theorem half_value (s:halfSeat N):
    (halfID N s).val=((owned s).col*W N+(owned s).row)*(2*NativeLayout.capacity N)+((owned s).copy*T N+(owned s).slot):=by
  rw [id_value];change (_*W N+_)*(NativeLayout.capacity N+NativeLayout.capacity N)+((within _ _).symm _).val=_
  rw [←two_mul,compact];rfl

def expand (H D x:ℕ):=x/H*D+x%H

theorem expanded (s:halfSeat N):
    (fullNum N (NativeSeatWords.baseline (a N) (h N) (by unfold a;omega) s)).val=
      expand (2*NativeLayout.capacity N) (4*NativeLayout.capacity N) (halfID N s).val:=by
  let a₀:=a N;let h₀:=h N;let pos:0<a₀:=by unfold a₀ a;omega
  let b:=NativeSeatWords.baseline a₀ h₀ pos s
  have words:owned b=owned s:=by
    exact congrArg (fun c=>Address.mk (owned s).row (owned s).col c s.2.val) (unmarked a₀ h₀ pos s.1.2)
  have small:(owned s).copy*T N+(owned s).slot<2*NativeLayout.capacity N:=by
    have t:=((within (a N) (half N)).symm (s.1.2,s.2)).isLt
    have w:=t.trans_eq (halfHeight N)
    rw [compact,←two_mul] at w;exact w
  rw [full_value,show owned (NativeSeatWords.baseline (a N) (h N) _ s)=owned s from words,half_value,expand]
  let w:=(owned s).col*W N+(owned s).row;let Z:=(owned s).copy*T N+(owned s).slot;let H:=2*NativeLayout.capacity N
  change w*(_)+Z=(w*H+Z)/H*_+(w*H+Z)%H
  have hp:0<H:=by omega
  rw [Nat.mul_comm w H,Nat.mul_add_div hp,Nat.div_eq_of_lt small,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.expanded
