import Paper7.AlgebraPermissionExposedInputFile
import Paper7.AlgebraPermissionDiagonalOrder

/-! A clause's actual byte offset determines the number of preceding
literal records, since each literal contributes B+2 additional bits.
The rank obtained in this way is the same rank used by the chronological
four-seat schedule and the subdivision. -/
namespace Paper7.PermissionExposedSourceOrdinal
open DefinitionalCNF CNFCloning PermissionExposedInputFile PermissionIndexedFile PermissionDiagonalOrder

theorem position {V:Type} (F:CNF V) (e:Position F):
    (numbering F e).val=total (F.take e.1.val)+e.2.val:=by
  induction F with
  | nil=>exact Fin.elim0 e.1
  | cons C F ih=>
    rcases e with ⟨c,j⟩
    induction c using Fin.cases with
    | zero=>change j.val=0+j.val;rw [Nat.zero_add]
    | succ c=>
      change C.length+(numbering F ⟨c,j⟩).val=total (C::F.take c.val)+j.val
      rw [ih];change C.length+(total (F.take c.val)+j.val)=C.length+total (F.take c.val)+j.val;omega

theorem offset {n:ℕ} (F:CNF (Fin n)) (c:ℕ) (inside:c≤F.length):
    start F c=3*width n F.length+1+c+total (F.take c)*(width n F.length+2):=by
  rw [start,clause_length,List.length_take,Nat.min_eq_left inside]
  change _+(c+total (F.take c)*_)=_;omega

theorem identified {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (r:ℕ):
    start F c.val=3*width n F.length+1+c.val+r*(width n F.length+2) ↔ r=total (F.take c.val):=by
  rw [offset F c.val c.isLt.le,Nat.add_left_cancel_iff]
  constructor
  · intro eq;exact (Nat.eq_of_mul_eq_mul_right (by omega) eq).symm
  · rintro rfl;rfl

theorem total_from_file {n:ℕ} (F:CNF (Fin n)) (h:ℕ):
    (write F).length=3*width n F.length+1+F.length+h*(width n F.length+2) ↔ h=Fintype.card (Position F):=by
  rw [PermissionIndexedFile.length,measured]
  change _+(total F)*(width n F.length+2)=_+h*(width n F.length+2) ↔ _
  rw [Nat.add_left_cancel_iff]
  constructor
  · intro eq;exact (Nat.eq_of_mul_eq_mul_right (by omega) eq).symm
  · rintro rfl;rfl

#print axioms position
#print axioms total_from_file
end Paper7.PermissionExposedSourceOrdinal
