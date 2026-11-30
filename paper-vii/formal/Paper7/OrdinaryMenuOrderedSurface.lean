import Paper7.OrdinaryMenuOrderedExtents
import Paper7.OrdinaryMenuOrderedSignFile
import Paper7.OrdinaryMenuPermissionTables

/-! A common finite alphabet for the exact physical model count and two
choices of signs. Transport across equal declared extents preserves every
file bit. The incidence list and every numerical location are retained. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedSurface
open DefinitionalCNF OrdinaryPermissions CNFCloning PermissionDiagonalOrder
open GlobalParityCompleteHost GlobalParitySignedModels OrdinaryMenuPermission HCPermissions
open OrderedExtents SourceFormula
open scoped Classical

variable {m n : ℕ}

def castForm (eq : n=m) (F : CNF (Fin n)) : CNF (Fin m) := rename (finCongr eq) F

theorem cast_id (F : CNF (Fin n)) : castForm rfl F=F := by
  simp [castForm,rename]

theorem cast_file (h : n=m) (F : CNF (Fin n)) :
    PermissionIndexedFile.write (castForm h F)=PermissionIndexedFile.write F := by
  cases h
  rw [cast_id]

theorem cast_count (h : n=m) (F : CNF (Fin n)) :
    Nat.card (model (castForm h F))=Nat.card (model F) := by cases h;rw [cast_id]

theorem natural_rows (h : n=m) (F : CNF (Fin n)) :
    rename Fin.val (castForm h F)=rename Fin.val F := by cases h;rw [cast_id]

theorem named_rows {A B : CNF (Fin n)}
    (rows : incidences (rename Fin.val A)=incidences (rename Fin.val B)) : incidences A=incidences B := by
  have h : (incidences A).map (List.map Fin.val)=(incidences B).map (List.map Fin.val) := by
    simpa only [incidences,rename,List.map_map,Function.comp_def] using rows
  exact List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective) h

def bitAt {X : Type} (F : CNF X) (i j : ℕ) : Bool := ((((F[i]?).getD [])[j]?).map Prod.snd).getD false

theorem bit {X : Type} (F : CNF X) (p : Position F) : bitAt F p.1.val p.2.val=F[p.1][p.2].2 := by
  simp [bitAt,p.1.isLt]

theorem cast_bit (h : n=m) (F : CNF (Fin n)) (i j : ℕ) : bitAt (castForm h F) i j=bitAt F i j := by
  cases h;rw [cast_id]

namespace Input
variable (p : OrderedExtents.Input) (t : HCPermissions.P (K:=p.k) (HCSwitch.loopless p.N)→Bool)

def extent : total (base p.d (w p.d) p.k t)=p.n := (PermissionCloneChart.literal p.d (w p.d) p.k t p.spin).1

def surface : CNF (Fin p.n) := castForm (extent p t) (form p.d (w p.d) p.k t)

theorem bytes : PermissionIndexedFile.write (surface p t)=PermissionIndexedFile.write (form p.d (w p.d) p.k t) := cast_file ..

theorem models : Nat.card (model (surface p t))=Nat.card (model (form p.d (w p.d) p.k t)) := cast_count ..

attribute [local irreducible] form GlobalParitySignedHost.raw

theorem same : incidences p.F=incidences (surface p t) := by
  apply named_rows
  rw [surface,natural_rows]
  exact (PermissionCloneChart.literal p.d (w p.d) p.k p.spin t).2

theorem unit_sign (z : CopyCuts.Port p.N p.k) :
    OrdinaryMenuPermission.readSign p.F (surface p t) (p.pins z)=t (.inr z) := by
  let a:=OrderedSourcePins.positive p.d (w p.d) p.k t z
  have u:=OrderedSourcePins.actual p.d (w p.d) p.k t z
  have s:=OrderedSourcePins.actual p.d (w p.d) p.k p.spin z
  have i : (p.pins z).1.val=a.1.val:=s.1.1.trans u.1.1.symm
  have j : (p.pins z).2.val=a.2.val:=s.1.2.trans u.1.2.symm
  change bitAt (castForm _ _) _ _=_
  rw [cast_bit,i,j,bit]
  exact u.2.2

variable {a h r : ℕ} {A : Type} [CommRing A]

theorem contraction (l : Nodes p.F→SourceSeats.Word a r) (c : Position p.F→SourceSeats.Word a r) :
    NativeNetwork.contraction (OrdinaryMenu.graph (h:=h) (sideOwner p.F) l c (signed (A:=A) p.F (surface p t)))=
      (Nat.card (model (form p.d (w p.d) p.k t)):A) :=
  (OrdinaryMenuPermission.physical p.F (surface p t) (same p t) l c).trans (congrArg Nat.cast (models p t))

end Input
end Paper7.OrdinaryMenuPublic.OrderedSurface
#print axioms Paper7.OrdinaryMenuPublic.OrderedSurface.Input.bytes
#print axioms Paper7.OrdinaryMenuPublic.OrderedSurface.Input.unit_sign
#print axioms Paper7.OrdinaryMenuPublic.OrderedSurface.Input.contraction
