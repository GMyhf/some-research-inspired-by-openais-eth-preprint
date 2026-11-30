import Paper7.AlgebraPermissionDiagonalLayout

/-! Actual predecessor reads in the two reserved packet patterns.
A selected hard endpoint has one shared private spin, every inactive
old endpoint sees zero, and an inactive terminal negative pin gives
one additional inspection of its final padding column. -/
namespace Paper7.PermissionDiagonalReads
open SourceSeats ExposureSeats NativeNetwork ExposedOrdinary NativePackets NativeTiles
  SubdivisionSpin MenuRows ZeroMode MeshRatio PermissionDiagonalSeats PermissionDiagonalLayout
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "P" => positions γ ids align
local notation "N" => Netw γ ids own T
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "t" => prev (k+2)
local notation "mid" => 2^(k+1)-1

theorem adjacent (x y:(N).E) (page:(P x).1=(P y).1) (shift:(P x).2.val=(P y).2.val+1):
    Reads L t x ((N).right y):=by
  exact PermissionUniversalPredecessor.reads N P (x:=x) (y:=y) (p:=(P x).1) (i:=(P x).2)
    (j:=(P y).2) rfl (Prod.ext page.symm rfl) shift

theorem hard (a:A) (s:Bool):Reads L t (.inl (align (.inl a,s))) (.inr (.inl (.inl a))):=by
  apply adjacent γ ids align own T _ (.inr (.inl (.inl a),s))
  · rw [PermissionDiagonalSlots.hard,PermissionDiagonalSlots.special];rfl
  · rw [PermissionDiagonalSlots.active_old,PermissionDiagonalSlots.active_bridge]

theorem inactive (u:U) (s:Bool) (z:ColBits (O).tiles (γ 0)):
    rowEmbed L O (γ 0) (route (O).tiles t (γ 0) z) (.inl (align (.inr u,s)))=false:=by
  exact PermissionUniversalPredecessor.beginning N P O _ _ (PermissionDiagonalSlots.inactive_old ..) rfl z

theorem isolated (a:A) (z:ColBits (O).tiles (γ 0)):
    rowEmbed L O (γ 0) (route (O).tiles t (γ 0) z) (.inr (.inl (.inl a),true))=false:=by
  exact PermissionUniversalPredecessor.beginning N P O _ _ (PermissionDiagonalSlots.active_bridge ..)
    (special_row ..) z

theorem middle (v:(A⊕U)×Bool) (j:Fin mid):
    Reads L t (.inr (.inr (.inl (v,j)),true)) (.inr (.inr (.inl (v,j)))):=by
  apply adjacent γ ids align own T _ (.inr (.inr (.inl (v,j)),false))
  · rfl
  · rcases v with ⟨a|u,s⟩
    · rw [PermissionDiagonalSlots.active_mid,PermissionDiagonalSlots.active_mid];simp
    · rw [PermissionDiagonalSlots.inactive_mid,PermissionDiagonalSlots.inactive_mid];simp

def terminal (k:ℕ):Fin (2^(k+1)-1):=⟨2^(k+1)-2,by have:=Nat.one_lt_two_pow (by omega:k+1≠0);omega⟩

theorem extra (u:U):
    Reads L t (.inr (.inl (.inr u),true)) (.inr (.inr (.inl ((.inr u,true),terminal k)))):=by
  apply adjacent γ ids align own T _ (.inr (.inr (.inl ((.inr u,true),terminal k)),true))
  · rfl
  · rw [PermissionDiagonalSlots.inactive_end,PermissionDiagonalSlots.inactive_mid]
    have p:=Nat.one_lt_two_pow (by omega:k+1≠0)
    have e:2^(k+2)=2^(k+1)*2:=pow_succ ..
    change 2^(k+2)-1=2*(2^(k+1)-2)+2+1
    omega

#print axioms hard
#print axioms inactive
#print axioms isolated
#print axioms middle
#print axioms extra
end Paper7.PermissionDiagonalReads
