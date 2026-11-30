import Paper7.AlgebraPermissionCoreSigns
import Paper7.AlgebraPermissionRepairedInputs

/-! Index all freely varying outer and internal arcs by distinct original
physical owners. The rest of the physical input is independent of the
values chosen for these indices. -/
namespace Paper7.PermissionCoreCoordinates

open Finset CopyCuts PermissionCoreSigns PermissionCoreSegment PermissionCorePhysical
  PermissionBundleFrame PermissionMarkedCube PermissionRepairedInputs SixSwitch
open scoped Classical

variable {N K:ℕ} {I:Type} [Fintype I]
  (s:Frame (Edge N) K) (R:Finset (Fin N)) (T:Blocks I (Fin N))
  (outer:I×Bool↪Edge N) (copy:I×Bool→Fin K)
  (far:∀t,T.port t∉R)
  (loc:∀t,(outer t).val=(v T t.1 (PermissionRepairSwitch.tail t.2).castSucc,v T t.1 (PermissionRepairSwitch.head t.2)))

def Index := (I×Bool)⊕Internal s R

include far loc in
omit [Fintype I] in
theorem outside (t:I×Bool) : (outer t).val.1∉R := by rw [loc];exact far _

def arcs : Index (I:=I) s R↪Edge N where
  toFun:=Sum.elim outer Subtype.val
  inj':=by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (outer.injective eq)
    · exact ((outside R T outer far loc x) ((show (outer x).val.1=y.val.val.1 from congrArg (fun e:Edge N=>e.val.1) eq) ▸ y.property.1)).elim
    · exact ((outside R T outer far loc y) ((show (outer y).val.1=x.val.val.1 from congrArg (fun e:Edge N=>e.val.1) eq.symm) ▸ x.property.1)).elim
    · exact congrArg Sum.inr (Subtype.ext eq)

noncomputable def owner : Index (I:=I) s R→Fin K :=
  Sum.elim copy (fun e=>unread s e.val e.property.2.2)

noncomputable def pin : Index (I:=I) s R↪Port N K where
  toFun t:=(arcs s R T outer far loc t,owner s R copy t)
  inj' _ _ eq := (arcs s R T outer far loc).injective (congrArg Prod.fst eq)

omit [Fintype I] in
theorem unread_ (empty:∀t,s (outer t,copy t)=none) (i:Index (I:=I) s R) :
    s (arcs s R T outer far loc i,owner s R copy i)=none := by
  cases i with
  | inl t=>exact empty t
  | inr e=>exact unread_spec s e.val e.property.2.2

variable (d:R)

noncomputable def target (b:I→Bool→Bool) (h:Internal s R→Bool) (e:Edge N) :=
  decide (raw T (induced s R h) b d e.val.1 e.val.2)

include far loc in
theorem outer_bit (b:I→Bool→Bool) (h:Internal s R→Bool) (i:I) (v_:Bool) : target s R T d b h (outer (i,v_))=b i v_ := by
  apply Bool.eq_iff_iff.mpr
  rw [target,decide_eq_true_eq]
  rw [raw,dif_neg (outside R T outer far loc (i,v_)),loc]
  exact PermissionRepairedInputs.live T b i v_

omit [Fintype I] in
theorem inner_bit (b:I→Bool→Bool) (h:Internal s R→Bool) (i:Internal s R) : target s R T d b h i.val=h i := by
  apply Bool.eq_iff_iff.mpr
  rw [target,decide_eq_true_eq,raw,dif_pos i.property.1,dif_pos i.property.2.1]
  exact PermissionCoreSigns.on s R h i

omit [Fintype I] in
theorem rest (b b':I→Bool→Bool) (h h':Internal s R→Bool) (e:Edge N)
    (unused:∀i,arcs s R T outer far loc i≠e) : target s R T d b h e=target s R T d b' h' e := by
  have ext (sign:I→Bool→Bool) : PermissionRepairSwitch.enabled T sign e.val.1 e.val.2 ↔ PermissionRepairSwitch.edge T e.val.1 e.val.2:=by
    apply PermissionRepairedInputs.frozen
    intro i v_ eq
    exact unused (.inl (i,v_)) (Subtype.ext ((loc _).trans eq.symm))
  have no (z:Internal s R→Bool) (hx:e.val.1∈R) (hy:e.val.2∈R): ¬induced s R z ⟨_,hx⟩ ⟨_,hy⟩ := by
    rintro ⟨t,eq,_⟩
    exact unused (.inr t) (Subtype.ext eq)
  unfold target raw
  by_cases x:e.val.1∈R <;> by_cases y:e.val.2∈R <;> simp only [x,y,dif_pos,ext,no]

#print axioms unread_
#print axioms outer_bit
#print axioms inner_bit
#print axioms rest
end Paper7.PermissionCoreCoordinates
