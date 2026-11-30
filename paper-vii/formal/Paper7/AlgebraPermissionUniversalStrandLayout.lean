import Paper7.AlgebraPermissionUniversalStrand
import Paper7.AlgebraPermissionUniversalPredecessor

/-! Each old row port physically reads its target's shared S column.
Every T pin reads T once and every vacancy pin reads its paired
vacant carrier in the opposite coordinate-zero orientation. -/
namespace Paper7.PermissionUniversalStrandLayout
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork SubdivisionSpin MeshRatio
attribute [local instance] Classical.propDecidable
variable {k r b:ℕ} {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R]
  (targets:A×Bool≃E×Bool) (slots:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

noncomputable abbrev net:=network own T (fun _:PermissionUniversalStrand.Units (A:=A) slots=>false)
noncomputable abbrev packing:=pack (net (A:=A) slots own T) (PermissionUniversalStrand.positions targets slots good).symm

theorem atSlot {x y:(net (A:=A) slots own T).E} {w:Segment k r b} {i j:Fin 4}
    (hx:PermissionUniversalStrand.positions targets slots good x=seat w i)
    (hy:PermissionUniversalStrand.positions targets slots good y=seat w j) (next:i.val=j.val+1):
    Reads (packing targets slots good own T) (prev (k+2)) x ((net (A:=A) slots own T).right y):=by
  apply PermissionUniversalPredecessor.reads _ _ hx hy
  change 4*w.2.val+i.val=4*w.2.val+j.val+1;omega

theorem hard (u:A) (s:Bool):Reads (packing targets slots good own T) (prev (k+2)) (.inl (targets (u,s))) (.inr (.inl u)):=by
  exact atSlot targets slots good own T (x:=.inl (targets (u,s))) (y:=.inr (.inl u,s))
    (PermissionUniversalStrand.old ..) (PermissionUniversalStrand.bridge ..) rfl

theorem chosen (e:E×Bool):Reads (packing targets slots good own T) (prev (k+2))
    (.inr (.inr (.inl e),true)) (.inr (.inr (.inl e))):=by
  exact atSlot targets slots good own T (w:=slots e) (i:=3) (j:=2) (x:=.inr (.inr (.inl e),true)) (y:=.inr (.inr (.inl e),false))
    (PermissionUniversalStrand.pad ..) (PermissionUniversalStrand.pad ..) rfl

theorem vacant (w:Vacant slots) (j:Fin 2):Reads (packing targets slots good own T) (prev (k+2))
    (.inr (.inr (.inr (w,j)),true)) (.inr (.inr (.inr (opposite slots good w,j)))):=by
  exact atSlot targets slots good own T (w:=(opposite slots good w).val) (i:=oddOffset j) (j:=evenOffset j)
    (x:=.inr (.inr (.inr (w,j)),true)) (y:=.inr (.inr (.inr (opposite slots good w,j)),false)) rfl rfl rfl

variable (l:V→Word (k+2) r) (c:E→Word (k+2) r) (load:∀q,cell (seat (slots q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (targets (u,false)).1=c (targets (u,true)).1)

noncomputable def rowWords:V⊕(PermissionUniversalStrand.Units (A:=A) slots×Bool)→Word (k+2) r:=
  Sum.elim l (fun q=>(cell (PermissionUniversalStrand.positions targets slots good (.inr q))).1)

noncomputable def colWords:E⊕PermissionUniversalStrand.Units (A:=A) slots→Word (k+2) r:=
  Sum.elim c (fun u=>(cell (PermissionUniversalStrand.positions targets slots good (.inr (u,false)))).2)

include load bundle in
theorem labels (z:Seat (k+2) r b):
    (rowWords targets slots good l ((net (A:=A) slots own T).left ((PermissionUniversalStrand.positions targets slots good).symm z)),
     colWords targets slots good c ((net (A:=A) slots own T).right ((PermissionUniversalStrand.positions targets slots good).symm z)))=cell z:=by
  obtain ⟨q,rfl⟩:=(PermissionUniversalStrand.positions targets slots good).surjective z;rw [Equiv.symm_apply_apply]
  rcases q with e|⟨u,s⟩
  · exact (PermissionUniversalStrand.old_cell targets slots good own l c load e).symm
  · cases s
    · rfl
    · exact Prod.ext rfl (PermissionUniversalStrand.col targets slots good own l c load bundle u).symm

noncomputable abbrev groups:=owners (net (A:=A) slots own T) (PermissionUniversalStrand.positions targets slots good).symm
  (rowWords targets slots good l) (colWords targets slots good c) (labels targets slots good own T l c load bundle) 0

#print axioms hard
#print axioms vacant
#print axioms labels
end Paper7.PermissionUniversalStrandLayout
