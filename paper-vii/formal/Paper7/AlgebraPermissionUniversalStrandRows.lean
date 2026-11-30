import Paper7.AlgebraPermissionUniversalStrandOwners

/-! Values of every actual old, free, primary and filler row at the four-seat minus-one query. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionUniversalStrandRows
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalStrandCheck PermissionUniversalStrandLayout PermissionUniversalStrandOwners
  PermissionUniversalVertex ZeroMode
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R] {k r b:ℕ}
  (P:A×Bool≃E×Bool) (loc:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (loc e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
  (l:V→Word (k+2) r) (c:E→Word (k+2) r) (load:∀q,cell (seat (loc q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (P (u,false)).1=c (P (u,true)).1)
local notation "L" => packing P loc good own T
local notation "O" => groups P loc good own T l c load bundle
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionUniversalStrand.Units (A:=A) loc=>false)
local notation "ha" => pos k
local notation "t" => prev (k+2)
variable (g:Fin r) (left:∀v,l v 0=g) (right:∀e,c e 0=g)
local notation "F" => FCol P loc good own T l c load bundle g
local notation "B" => FRow P loc good own T l c load bundle g
local notation "π" => perm P loc good own T l c load bundle g
local notation "J" => ownerSplit P loc good own T l c load bundle g right
local notation "H" => second P loc good own T l c load bundle g left

noncomputable def spin (x:Owned L O g→Bool):(net (A:=A) loc own T).E→Bool:=
  rowEmbed L O g (route (O).tiles t g (assign L O D (fun u=>x u.1)))
noncomputable def term (x:Owned L O g→Bool) (v:Vert L O g):R:=
  table (N:=net (A:=A) loc own T) v.val (-1) (fun e=>spin P loc good own T l c load bundle g x e.val)

include left right in
theorem hard_value (x:Owned L O g→Bool) (v:V):
    term P loc good own T l c load bundle g x ⟨.inl v,left v⟩=
      PermissionUniversalWarp.port own T (-1) (fun q=>x (J (.inr (.inl (P.symm q).1)))) v:=by
  apply PermissionUniversalWarp.port_value
  intro e
  obtain ⟨⟨a,s⟩,he⟩:=P.surjective e.val
  change spin P loc good own T l c load bundle g x (.inl e.val)=_
  change rowEmbed L O g _ (.inl e.val)=_
  have belongs:(O).rg ((net (A:=A) loc own T).left (.inl (P (a,s))))=g:=by change l (own _) 0=g;apply left
  have hit:=physical_spin L O D S ha t (printed 0) (active _) (hard P loc good own T a s) belongs x
  rw [←he,Equiv.symm_apply_apply];exact hit

theorem free (x:Owned L O g→Bool) (u:PermissionUniversalStrand.Units (A:=A) loc)
    (h:(O).rg (.inr (u,false))=g):term P loc good own T l c load bundle g x ⟨.inr (u,false),h⟩=1:=by
  unfold term;rw [PermissionUniversalLocal.unary];rfl

include right in
theorem first_value (x:Owned L O g→Bool) (u:B):
    term P loc good own T l c load bundle g x ⟨.inr (.inr u.val,true),u.property⟩=
      PermissionUniversalFiller.test (x (J (.inr (.inr (π u))))):=by
  unfold term;rw [PermissionUniversalLocal.unary]
  change PermissionUniversalSoft.kernel (-1:R) false (spin P loc good own T l c load bundle g x (.inr (.inr u.val,true)))=_
  have hit:=physical_spin L O D S ha t (printed 0) (active _) (first P loc good own T u.val) u.property x
  exact congrArg (PermissionUniversalSoft.kernel (-1:R) false) hit

include left right in
theorem second_value (x:Owned L O g→Bool) (a:A):
    term P loc good own T l c load bundle g x ⟨.inr (.inl a,true),special_row P loc good own T l c load bundle g left a true⟩=
      if h:Live P loc a then PermissionUniversalFiller.test (x (J (.inr (.inr (H ⟨a,h⟩))))) else 1:=by
  unfold term;rw [PermissionUniversalLocal.unary]
  change PermissionUniversalSoft.kernel (-1:R) false (spin P loc good own T l c load bundle g x (.inr (.inl a,true)))=_
  have here:=special_row P loc good own T l c load bundle g left a true
  by_cases ha_:Live P loc a
  · rw [dif_pos ha_]
    have hit:=physical_spin L O D S ha t (printed 0) (active _) (reads_extra P loc good own T ⟨a,ha_⟩) here x
    exact congrArg (PermissionUniversalSoft.kernel (-1:R) false) hit
  · rw [dif_neg ha_]
    have miss:=PermissionUniversalPredecessor.beginning (net (A:=A) loc own T)
      (PermissionUniversalStrand.positions P loc good) O g (.inr (.inl a,true)) (no_test P loc good ha_) here (assign L O D (fun u=>x u.1))
    unfold spin;rw [miss];simp [PermissionUniversalSoft.kernel]

#print axioms hard_value
#print axioms first_value
#print axioms second_value
end Paper7.PermissionUniversalStrandRows
