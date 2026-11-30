import Paper7.AlgebraPermissionDiagonalSeats

/-! Exact public slot numbers on selected and unselected reserved
packets, as well as both wires of every nonreserved padding pair. -/
namespace Paper7.PermissionDiagonalSlots
open SourceSeats ExposureSeats PermissionDiagonalSeats
open scoped Classical
variable {A U E:Type} {k r b:ℕ} (γ:Word (k+2) r) (ids:(A⊕U)×Bool ↪ Copies b)
  (align:(A⊕U)×Bool≃E×Bool)
local notation "P" => positions γ ids align
local notation "L" => 2^(k+2)
local notation "mid" => 2^(k+1)-1

theorem rot_inc {n:ℕ} (j:Fin n) (h:j.val+1<n):(finRotate n j).val=j.val+1:=by
  cases n with
  | zero=>exact Fin.elim0 j
  | succ n=>simp [Fin.val_add,Nat.mod_eq_of_lt h]
theorem rot_last {n:ℕ} (j:Fin n) (h:j.val+1=n):(finRotate n j).val=0:=by
  cases n with
  | zero=>exact Fin.elim0 j
  | succ n=>have eq:j=Fin.last n:=Fin.ext (by simpa using h)
            rw [eq,finRotate_last];rfl

theorem hard (v:(A⊕U)×Bool):
    P (.inl (align v))=rotate γ ids (PermissionDiagonalSeats.page γ ids v,extreme (k+2) false):=by
  change rotate γ ids (PermissionUniversalSeats.positions γ ids (.inl (align.symm (align v))))=_
  rw [Equiv.symm_apply_apply,PermissionUniversalSeats.old];rfl
theorem special (u:A⊕U) (s:Bool):
    P (.inr (.inl u,s))=rotate γ ids (PermissionDiagonalSeats.page γ ids (u,s),extreme (k+2) true):=rfl
theorem middle (v:(A⊕U)×Bool) (j:Fin mid) (s:Bool):
    P (.inr (.inr (.inl (v,j)),s))=rotate γ ids
      (PermissionDiagonalSeats.page γ ids v,PermissionUniversalSeats.edgeSlot (.inr (j,s))):=rfl

theorem active_old (a:A) (s:Bool):(P (.inl (align (.inl a,s)))).2.val=1:=by
  rw [hard,shifted]
  apply rot_inc
  simp [extreme]
theorem active_bridge (a:A) (s:Bool):(P (.inr (.inl (.inl a),s))).2.val=0:=by
  rw [special,shifted]
  apply rot_last;change L-1+1=L;exact Nat.sub_add_cancel Nat.one_le_two_pow
theorem inactive_old (u:U) (s:Bool):(P (.inl (align (.inr u,s)))).2.val=0:=by rw [hard,still];rfl
theorem inactive_end (u:U) (s:Bool):(P (.inr (.inl (.inr u),s))).2.val=L-1:=by rw [special,still];rfl

theorem active_mid (a:A) (s:Bool) (j:Fin mid) (t:Bool):
    (P (.inr (.inr (.inl ((.inl a,s),j)),t))).2.val=2*j.val+(if t then 3 else 2):=by
  rw [middle,shifted]
  have hi:=j.isLt;have p:=Nat.two_pow_pos (k+1)
  have limit: (PermissionUniversalSeats.edgeSlot (k:=k) (.inr (j,t))).val+1<L:=by
    have eq:L=2^(k+1)*2:=pow_succ ..
    cases t
    · change 2*j.val+1+1<L;omega
    · change 2*j.val+2+1<L;omega
  change (finRotate L _).val=_
  rw [rot_inc _ limit];cases t <;> simp [PermissionUniversalSeats.edgeSlot]
theorem inactive_mid (u:U) (s:Bool) (j:Fin mid) (t:Bool):
    (P (.inr (.inr (.inl ((.inr u,s),j)),t))).2.val=2*j.val+(if t then 2 else 1):=by
  rw [middle,still];rfl

theorem empty (v:PermissionUniversalSeats.Vac γ ids) (j:Slot k) (i:Fin 2) (s:Bool):
    P (.inr (.inr (.inr (v,j,i)),s))=
      ((PermissionUniversalSeats.regular γ ids ((v,j,i),s)).1.val,(PermissionUniversalSeats.regular γ ids ((v,j,i),s)).2):=by
  apply vacant

#print axioms active_old
#print axioms active_mid
#print axioms inactive_end
#print axioms empty
end Paper7.PermissionDiagonalSlots
