import Paper7.PermissionBareVacantRows
import Paper7.PermissionBareVacancyRank
import Paper7.PermissionBareOccupied

/-! Full-column numbering of old wires works in either physical half.
Every source occurrence supplies two distinct places in one column.
Consequently the number of vacancy flags up to a column boundary is
even in the baseline, and consecutive filler wires can share a column. -/
namespace Paper7.PermissionBareWholeSlots
open PermissionBareSegmentBits PermissionBareVacantRows PermissionExposedFirstFit
open PermissionBareVacancyRank PermissionExposedCompactRank PermissionBareOccupied
variable {q:ℕ} [NeZero q]

def wire (R:ℕ) (es:ℕ→Pair q) (H:ℕ) (a:ℕ×Bool):ℕ:=
  coord q H (4096*(owner (es a.1) a.2).val) (4096*(color R es a.1).val) (ordinal R es a.1 a.2)
def span (q H:ℕ):=(4096*q)*H

omit [NeZero q] in
theorem column_of {r c t H:ℕ} (row:r<4096*q) (slot:t<H):
    coord q H r c t/span q H=c:=by
  have z:r*H+t<(4096*q)*H:=by
    calc _ < r*H+H:=Nat.add_lt_add_left slot _
         _ = (r+1)*H:=(Nat.succ_mul _ _).symm
         _ ≤ _:=Nat.mul_le_mul_right H row
  have pos:0<span q H:=lt_of_le_of_lt (Nat.zero_le _) z
  change r*H+t<span q H at z
  rw [show coord q H r c t=(r*H+t)+span q H*c by unfold coord span;ring,
    Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt z,Nat.zero_add]

theorem ordered_column (R:ℕ) (es:ℕ→Pair q) (H:ℕ) (a:ℕ×Bool) (slot:ordinal R es a.1 a.2<H):
    wire R es H a/span q H=4096*(color R es a.1).val:=
  column_of (Nat.mul_lt_mul_of_pos_left (owner (es a.1) a.2).isLt (by decide)) slot

omit [NeZero q] in
theorem num_unique {H r c z r' c' z':ℕ} (row:r<4096*q) (row':r'<4096*q) (slot:z<H) (slot':z'<H)
    (eq:coord q H r c z=coord q H r' c' z'):r=r' ∧ c=c' ∧ z=z':=by
  have col:c=c':=(column_of row slot).symm.trans ((congrArg (·/span q H) eq).trans (column_of row' slot'))
  subst c'
  have unit:0<H:=by omega
  have mod_:=congrArg (·%H) eq
  simp only [coord,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt slot,Nat.mod_eq_of_lt slot'] at mod_
  unfold coord at eq;rw [mod_] at eq
  have d:=(Nat.eq_of_mul_eq_mul_right unit (Nat.add_right_cancel eq))
  exact ⟨Nat.add_left_cancel d,rfl,mod_⟩

theorem complete (R K H:ℕ) (es:ℕ→Pair q) (s:ℕ) (fit:∀i:Fin K,∀b,ordinal R es i.val b<R):
    Old R K es H s ↔ ∃i:Fin K,∃b:Bool,wire R es H (i.val,b)=s:=by
  constructor
  · rintro ⟨r,c,z,_,eq,lt⟩
    obtain ⟨i,b,hr,hc,hz⟩:=(interval R es K r c z).mpr lt
    refine ⟨i,b,?_⟩;unfold wire;rw [hr,hc,hz,eq]
  · rintro ⟨i,b,rfl⟩
    exact ⟨_,_,_,fit i b,rfl,(interval ..).mp ⟨i,b,rfl,rfl,rfl⟩⟩

theorem distinct (R K H:ℕ) (es:ℕ→Pair q) (fit:∀i:Fin K,∀b,ordinal R es i.val b<H):
    Function.Injective (fun s:Fin K×Bool=>wire R es H (s.1.val,s.2)):=by
  rintro ⟨i,b⟩ ⟨j,e⟩ eq
  obtain ⟨r,c,z⟩:=num_unique (q:=q) (Nat.mul_lt_mul_of_pos_left (owner (es i.val) b).isLt (by decide))
    (Nat.mul_lt_mul_of_pos_left (owner (es j.val) e).isLt (by decide)) (fit i b) (fit j e) eq
  have hr:owner (es i.val) b=owner (es j.val) e:=Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide:0<4096) r)
  have hc:color R es i.val=color R es j.val:=Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide:0<4096) c)
  have both:((i.val,b):ℕ×Bool)=(j.val,e):=injective R es (Prod.ext hr (Prod.ext hc z))
  exact Prod.ext (Fin.ext (congrArg Prod.fst both)) (congrArg (fun p:ℕ×Bool=>p.2) both)

end Paper7.PermissionBareWholeSlots
#print axioms Paper7.PermissionBareWholeSlots.complete
#print axioms Paper7.PermissionBareWholeSlots.distinct
