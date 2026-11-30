import Paper7.AlgebraPermissionUniversalStrandLayout

/-! A second negative test can only read the final filling column of
the preceding four-seat block. The actual extra-test relation is a
partial injection, including the no-predecessor packet boundary. -/
namespace Paper7.PermissionUniversalStrandCheck
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalStrandLayout
attribute [local instance] Classical.propDecidable
variable {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R] {k r b:ℕ}
  (targets:A×Bool≃E×Bool) (slots:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

abbrev Filler:=(E×Bool)⊕(Vacant slots×Fin 2)
noncomputable def endCol (w:Segment k r b):Filler slots:=
  ((segments slots).symm w).elim Sum.inl (fun v=>.inr ((opposite slots good).symm v,1))

omit [Fintype E] [Fintype A] in
theorem end_position (w:Segment k r b):
    PermissionUniversalStrand.positions targets slots good (.inr (.inr (endCol slots good w),true))=seat w 3:=by
  obtain ⟨q|v,rfl⟩:=(segments slots).surjective w
  · simp only [endCol,Equiv.symm_apply_apply,Sum.elim_inl];rfl
  · simp only [endCol,Equiv.symm_apply_apply,Sum.elim_inr]
    change seat ((opposite slots good) ((opposite slots good).symm v)).val (oddOffset 1)=seat v.val 3
    rw [Equiv.apply_symm_apply];rfl

include targets in
omit [Fintype E] [Fintype A] in
theorem end_inj:Function.Injective (endCol slots good):=by
  intro q w eq
  have h:=congrArg (fun f:Filler slots=>PermissionUniversalStrand.positions targets slots good (.inr (.inr f,true))) eq
  change PermissionUniversalStrand.positions targets slots good (.inr (.inr (endCol slots good q),true))=PermissionUniversalStrand.positions targets slots good (.inr (.inr (endCol slots good w),true)) at h
  rw [end_position,end_position] at h
  have hp:=congrArg Prod.fst h
  have hv:=congrArg (fun z:Seat (k+2) r b=>z.2.val) h
  change 4*q.2.val+3=4*w.2.val+3 at hv
  exact Prod.ext hp (Fin.ext (by omega))

def before (w:Segment k r b) (h:0<w.2.val):Segment k r b:=(w.1,⟨w.2.val-1,by have:=w.2.isLt;omega⟩)

def Live (a:A):Prop:=0<(slots (targets (a,true))).2.val
noncomputable def extra (a:{a:A // Live targets slots a}):Filler slots:=
  endCol slots good (before (slots (targets (a.val,true))) a.property)

omit [Fintype E] [Fintype A] in
theorem extra_inj:Function.Injective (extra targets slots good):=by
  intro x y eq
  have e:before (slots (targets (x.val,true))) x.property=before (slots (targets (y.val,true))) y.property:=
    end_inj targets slots good eq
  have pp:=congrArg Prod.fst e
  have vv:=congrArg (fun w:Segment k r b=>w.2.val) e
  change (slots (targets (x.val,true))).2.val-1=(slots (targets (y.val,true))).2.val-1 at vv
  have hx:=x.property;have hy:=y.property;unfold Live at hx hy
  apply Subtype.ext
  exact congrArg Prod.fst (targets.injective (slots.injective (Prod.ext pp (Fin.ext (by omega)))))

theorem reads_extra (u:{a:A //Live targets slots a}):
    Reads (PermissionUniversalStrandLayout.packing targets slots good own T) (prev (k+2))
      (.inr (.inl u.val,true)) (.inr (.inr (extra targets slots good u))):=by
  let w:=slots (targets (u.val,true))
  let v:=before w u.property
  have row:=PermissionUniversalStrand.bridge targets slots good u.val true
  have col:=end_position targets slots good v
  apply PermissionUniversalPredecessor.reads (net (A:=A) slots own T) (PermissionUniversalStrand.positions targets slots good) (x:=.inr (.inl u.val,true)) (y:=.inr (.inr (extra targets slots good u),true)) row col
  change 4*w.2.val+0=4*(w.2.val-1)+3+1
  have h:0<w.2.val:=u.property;omega

omit [Fintype E] [Fintype A] in
theorem no_test {u:A} (none:¬Live targets slots u):
    (PermissionUniversalStrand.positions targets slots good (.inr (.inl u,true))).2.val=0:=by
  rw [PermissionUniversalStrand.bridge]
  change 4*(slots (targets (u,true))).2.val+0=0
  unfold Live at none;omega

#print axioms extra_inj
#print axioms reads_extra
#print axioms no_test
end Paper7.PermissionUniversalStrandCheck
