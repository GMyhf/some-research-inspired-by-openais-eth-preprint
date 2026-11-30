import Paper7.FinitePrecisionModeLabels

/-! Enumerate the occupied slots of a real packet in increasing physical
order. The list and both directions of its numbering are executable. -/
namespace Paper7.NativePhysicalSlots
variable {n:ℕ} {A:Type} [DecidableEq A]

def slots (f:Fin n→Bool):List (Fin n):=(List.finRange n).filter f

theorem member (f:Fin n→Bool) (j:Fin n):j∈slots f ↔ f j=true:=by simp [slots]

def ordinal (f:Fin n→Bool) (j:Fin n) (h:f j=true):Fin (slots f).length:=
  ⟨(slots f).idxOf j,List.idxOf_lt_length_iff.mpr ((member f j).2 h)⟩

def physical (f:Fin n→Bool) (j:Fin (slots f).length):Fin n:=(slots f).get j

theorem occupied (f:Fin n→Bool) (j:Fin (slots f).length):f (physical f j)=true:=
  (member f _).1 ((slots f).get_mem j)

theorem occupied_ordinal (f:Fin n→Bool) (j:Fin n) (h:f j=true):physical f (ordinal f j h)=j:=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((member f j).2 h))

theorem ordinal_occupied (f:Fin n→Bool) (j:Fin (slots f).length):ordinal f (physical f j) (occupied f j)=j:=
  Fin.ext (List.idxOf_getElem ((List.nodup_finRange n).filter f) j.val j.isLt)

theorem physical_inj (f:Fin n→Bool):Function.Injective (physical f):=
  List.nodup_iff_injective_get.mp ((List.nodup_finRange n).filter f)

def mask (f:Fin n→Bool) (tag:Fin n→A) (a:A) (i:Fin n):Bool:=f i && decide (tag i=a)

theorem masked (f:Fin n→Bool) (tag:Fin n→A) (g:A) (i:Fin (slots (mask f tag g)).length):
    f (physical (mask f tag g) i)=true ∧ tag (physical (mask f tag g) i)=g:=by
  simpa only [mask,Bool.and_eq_true,decide_eq_true_eq] using occupied (mask f tag g) i

def includeSlot (f:Fin n→Bool) (tag:Fin n→A) (u:(g:A)×Fin (slots (mask f tag g)).length):Fin (slots f).length:=
  ordinal f (physical (mask f tag u.1) u.2) (masked f tag u.1 u.2).1

theorem at_include (f:Fin n→Bool) (tag:Fin n→A) (u:(g:A)×Fin (slots (mask f tag g)).length):
    physical f (includeSlot f tag u)=physical (mask f tag u.1) u.2:=occupied_ordinal ..

def splitSlot (f:Fin n→Bool) (tag:Fin n→A) (u:Fin (slots f).length):(g:A)×Fin (slots (mask f tag g)).length:=
  ⟨tag (physical f u),ordinal _ (physical f u) (by simp only [mask,occupied f u,decide_true,Bool.and_self])⟩

theorem include_inj (f:Fin n→Bool) (tag:Fin n→A):Function.Injective (includeSlot f tag):=by
  rintro ⟨g,x⟩ ⟨h,y⟩ eq
  have v:physical (mask f tag g) x=physical (mask f tag h) y:=
    (at_include f tag ⟨g,x⟩).symm.trans ((congrArg (physical f) eq).trans (at_include f tag ⟨h,y⟩))
  have same:g=h:=(masked f tag g x).2.symm.trans ((congrArg tag v).trans (masked f tag h y).2)
  subst h;exact congrArg (Sigma.mk g) (physical_inj _ v)

theorem include_split (f:Fin n→Bool) (tag:Fin n→A) (i:Fin (slots f).length):
    includeSlot f tag (splitSlot f tag i)=i:=by
  apply physical_inj f
  rw [at_include];dsimp only [splitSlot];apply occupied_ordinal

def partition (f:Fin n→Bool) (tag:Fin n→A):((g:A)×Fin (slots (mask f tag g)).length)≃Fin (slots f).length where
  toFun:=includeSlot f tag
  invFun:=splitSlot f tag
  left_inv:=fun u=>include_inj f tag (include_split f tag (includeSlot f tag u))
  right_inv:=include_split f tag

theorem count (f:Fin n→Bool):(slots f).length≤n:=by
  simpa only [List.length_finRange] using (List.filter_sublist (p:=f) (l:=List.finRange n)).length_le

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.partition
