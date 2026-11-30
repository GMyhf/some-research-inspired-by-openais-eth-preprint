import Paper7.AlgebraPermissionCorePhysical
import Paper7.AlgebraPermissionSecretSurvivors

/-! Every internal arc with an incomplete bundle has its own free
physical representative. Completed internal bundles are all forbidden
on the chosen pure arena. -/
namespace Paper7.PermissionCoreSigns

open Finset CopyCuts CycleCompletion PermissionSecretTour PermissionPureVertices
  PermissionRepairVertices PermissionPhysicalSecret PermissionSecretSurvivors PermissionBundleFrame
open scoped Classical

variable {N K:ℕ} (s:Frame (Edge N) K) (z:Spanning (Fin N)) (R:Finset (Fin N))

def Internal := {e:Edge N // e.val.1∈R ∧ e.val.2∈R ∧ e∉closed s}

def induced (b:Internal s R→Bool) (x y:R) : Prop := ∃e:Internal s R,e.val.val=(x.val,y.val) ∧ b e=true

theorem on (b:Internal s R→Bool) (e:Internal s R):
    induced s R b ⟨e.val.val.1,e.property.1⟩ ⟨e.val.val.2,e.property.2.1⟩ ↔ b e=true := by
  constructor
  · rintro ⟨j,eq,h⟩
    have same:j=e:=Subtype.ext (Subtype.ext eq)
    exact same ▸ h
  · intro h;exact ⟨e,rfl,h⟩

theorem closed_zero (b:Internal s R→Bool) (x y:R) (e:Edge N) (endpoints:e.val=(x.val,y.val)) (closed_:e∈closed s) :
    ¬induced s R b x y := by
  rintro ⟨j,eq,_⟩
  have same:j.val=e:=Subtype.ext (eq.trans endpoints.symm)
  exact j.property.2.2 (same ▸ closed_)

theorem compulsory (e:Edge N) (h:e∈closed s) (val:law (physical N) z e=true) :
    physical N e∈compelled s z := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,val⟩,rfl⟩

theorem forbidden (e:Edge N) (h:e∈closed s) (val:law (physical N) z e=false) :
    physical N e∈prohibited s z := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,by simp [val]⟩,rfl⟩

theorem compulsory_out (e:Edge N) (h:physical N e∈compelled s z) :
    e.val.1∈avoided s z := by
  apply mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨physical N e,h,?_⟩)))
  exact mem_insert_self _ _

theorem fresh (pure:∀v∈R,v∉avoided s z) (e:Edge N) (in_:e.val.1∈R)
    (ok:¬banned (prohibited s z) e.val.1 e.val.2) : e∉closed s := by
  intro full
  cases bit:law (physical N) z e with
  | false=>exact ok ⟨physical N e,forbidden s z e full bit,rfl⟩
  | true=>exact pure _ in_ (compulsory_out s z e (compulsory s z e full bit))

noncomputable def encode (H:R→R→Prop) (e:Internal s R) :=
  decide (H ⟨e.val.val.1,e.property.1⟩ ⟨e.val.val.2,e.property.2.1⟩)

theorem encoded (pure:∀v∈R,v∉avoided s z) (H:R→R→Prop)
    (fits:∀x y,H x y→ x≠y ∧ ¬banned (prohibited s z) x.val y.val) :
    ∀x y:R,induced s R (encode s R H) x y ↔ H x y := by
  intro x y
  constructor
  · rintro ⟨e,h,bit⟩
    have xx:(⟨e.val.val.1,e.property.1⟩:R)=x:=Subtype.ext (congrArg Prod.fst h)
    have yy:(⟨e.val.val.2,e.property.2.1⟩:R)=y:=Subtype.ext (congrArg Prod.snd h)
    exact xx ▸ yy ▸ of_decide_eq_true bit
  · intro h
    obtain ⟨ne,ok⟩:=fits x y h
    let e:Edge N:=⟨(x.val,y.val),decide_eq_true (fun eq=>ne (Subtype.ext eq))⟩
    let j:Internal s R:=⟨e,x.property,y.property,fresh s z R pure e x.property ok⟩
    exact ⟨j,rfl,decide_eq_true h⟩

variable {I:Type} (T:SixSwitch.Blocks I (Fin N)) (d:R)

theorem fixed (pure:∀v∈R,v∉avoided s z) (S:I→Bool→Bool) (b:Internal s R→Bool)
    (safe:∀x y,¬PermissionCoreSegment.internal R d x → PermissionRepairSwitch.edge T x y → ¬banned (prohibited s z) x y)
    (ones:∀e∈compelled s z,PermissionRepairSwitch.enabled T S e.val.1 e.val.2) (e:Edge N) (c:e∈closed s) :
    decide (PermissionCorePhysical.raw T (induced s R b) S d e.val.1 e.val.2)=law (physical N) z e := by
  cases val:law (physical N) z e with
  | true=>
    have hc:=compulsory s z e c val
    have out:e.val.1∉R:=fun h=>pure _ h (compulsory_out s z e hc)
    exact decide_eq_true ((dif_neg out).mpr (ones (physical N e) hc))
  | false=>
    apply decide_eq_false
    intro legal
    have reject (outside:¬PermissionCoreSegment.internal R d e.val.1) (use:PermissionRepairSwitch.edge T e.val.1 e.val.2):False:=
      safe _ _ outside use ⟨physical N e,forbidden s z e c val,rfl⟩
    by_cases hx:e.val.1∈R
    · have inside:=(dif_pos hx).mp legal
      by_cases hy:e.val.2∈R
      · exact closed_zero s R b ⟨_,hx⟩ ⟨_,hy⟩ e rfl c ((dif_pos hy).mp inside)
      · have ext:=(dif_neg hy).mp inside
        exact reject (fun h=>h.2 ext.1) ext.2.1
    · exact reject (fun h=>hx h.1) ((dif_neg hx).mp legal).1

#print axioms on
#print axioms fresh
#print axioms encoded
#print axioms fixed
end Paper7.PermissionCoreSigns
