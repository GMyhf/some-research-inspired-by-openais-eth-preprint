import Paper7.AlgebraPermissionUniversalSeats
import Paper7.AlgebraPermissionUniversalRight
import Paper7.AlgebraPermissionUniversalVertex

/-! Full words, original owner groups, and the exact hard and pin reads
of the whole-packet right endpoint. -/
namespace Paper7.PermissionUniversalLayout
open SourceSeats PermissionUniversalSeats ExposedOrdinary NativeNetwork NativePackets NativeTiles NativeCauchy
  SubdivisionSpin MenuRows ZeroMode Finset
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E V R:Type} [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+2) r) (copies:E×Bool ↪ Copies b)
variable (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

noncomputable abbrev Netw:=network own T (fun _:PermissionUniversalSeats.Units γ copies=>false)
noncomputable def rowWord:V⊕(PermissionUniversalSeats.Units γ copies×Bool)→Word (k+2) r:=
  Sum.elim (fun _=>γ) (fun p=>(cell (positions γ copies (.inr p))).1)
noncomputable def colWord:E⊕PermissionUniversalSeats.Units γ copies→Word (k+2) r:=
  Sum.elim (fun _=>γ) (fun u=>(cell (positions γ copies (.inr (u,false)))).2)

theorem labels (z:Seat (k+2) r b):
    (rowWord (V:=V) γ copies ((Netw γ copies own T).left ((positions γ copies).symm z)),
    colWord γ copies ((Netw γ copies own T).right ((positions γ copies).symm z)))=cell z:=by
  obtain ⟨q,rfl⟩:=(positions γ copies).surjective z;rw [Equiv.symm_apply_apply]
  rcases q with e|⟨u,s⟩
  · rw [old,cell_diag];rfl
  · cases s
    · rfl
    · exact Prod.ext rfl (columns γ copies u).symm

noncomputable abbrev packing:=pack (Netw γ copies own T) (positions γ copies).symm
noncomputable abbrev groups:=owners (Netw γ copies own T) (positions γ copies).symm
  (rowWord γ copies) (colWord γ copies) (labels γ copies own T) 0

theorem true_load (c:Cell (k+2) r):Fintype.card {q:(Netw γ copies own T).E //
    (rowWord γ copies ((Netw γ copies own T).left q),colWord γ copies ((Netw γ copies own T).right q))=c}=b*4*2^(k+2):=by
  let e: {z:Seat (k+2) r b // cell z=c} ≃ {q:(Netw γ copies own T).E //
    (rowWord γ copies ((Netw γ copies own T).left q),colWord γ copies ((Netw γ copies own T).right q))=c}:=
    Equiv.subtypeEquiv (positions γ copies).symm (fun z=>⟨fun h=>(labels γ copies own T z).trans h,fun h=>(labels γ copies own T z).symm.trans h⟩)
  exact (Fintype.card_congr e).symm.trans (class_size c)

theorem special_owner (e:E):(groups γ copies own T).cg (.inr (.inl e))=γ 0:=by
  change (cell (positions γ copies (.inr (.inl e,false)))).2 0=γ 0
  rw [special,cell_diag]

theorem hard_read (e:E) (s:Bool):
    Reads (packing γ copies own T) (MeshRatio.last (k+2+1)) (.inl (e,s)) (.inr (.inl e)):=by
  let v:=PermissionUniversalSeats.page γ copies (e,s)
  let p:Fin (SourceSeats.pages (k+2) r b):=(SourceSeats.page (k+2) r b).symm v
  refine ⟨p,extreme _ false,extreme _ true,?_,?_,?_⟩
  · change (positions γ copies).symm (SourceSeats.page _ _ _ p,extreme _ false)=_
    rw [show SourceSeats.page _ _ _ p=v from Equiv.apply_symm_apply ..];exact (positions γ copies).symm_apply_eq.mpr (old γ copies _).symm
  · apply congrArg (Netw γ copies own T).right (a₂:=Sum.inr (Sum.inl e,s))
    change (positions γ copies).symm (SourceSeats.page _ _ _ p,extreme _ true)=_
    rw [show SourceSeats.page _ _ _ p=v from Equiv.apply_symm_apply ..];exact (positions γ copies).symm_apply_eq.mpr (special γ copies e s).symm
  · rw [PermissionUniversalRight.node_right];change (2^(k+2):ℕ)-1=((2^(k+2)-1:ℕ):ℤ)-0
    rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_one,sub_zero]

theorem pin_misses (u:PermissionUniversalSeats.Units γ copies) (g:Fin r)
    (h:(groups γ copies own T).rg (.inr (u,true))=g) (x:ColBits (groups γ copies own T).tiles g):
    rowEmbed (packing γ copies own T) (groups γ copies own T) g
      (route (groups γ copies own T).tiles (MeshRatio.last (k+2+1)) g x) (.inr (u,true))=false:=by
  let F:=packing γ copies own T
  let O:=groups γ copies own T
  obtain ⟨p,q,i,he⟩:=row_rep F O (Sum.inr (u,true))
  have eq:q=g:=(O.row_in p q i).symm.trans (he ▸ h)
  subst q
  have ref:=congrArg (positions γ copies) he.symm
  change positions γ copies ((positions γ copies).symm (SourceSeats.page _ _ _ p,(O.tiles.rowAt p ⟨g,i⟩)))=_ at ref
  rw [Equiv.apply_symm_apply] at ref
  have val:=congrArg (fun z:Seat (k+2) r b=>z.2.val) ref
  change (O.tiles.rowAt p ⟨g,i⟩).val=(positions γ copies (.inr (u,true))).2.val at val
  have pos:=pin_slot γ copies u
  rw [he,row_physical]
  apply shifted_missing;intro j hj
  change node (origin (k+2)) (MeshRatio.last (k+2+1))=
    ((O.tiles.colAt p ⟨g,j.1,j.2⟩).val:ℤ)-((O.tiles.rowAt p ⟨g,i⟩).val:ℤ) at hj
  rw [PermissionUniversalRight.node_right] at hj
  have lim:=(O.tiles.colAt p ⟨g,j.1,j.2⟩).isLt
  change (O.tiles.colAt p ⟨g,j.1,j.2⟩).val<2^(k+2) at lim
  have hj' : ((2^(k+2):ℕ):ℤ)-1=((O.tiles.colAt p ⟨g,j.1,j.2⟩).val:ℤ)-((O.tiles.rowAt p ⟨g,i⟩).val:ℤ):=hj
  omega

#print axioms true_load
#print axioms hard_read
#print axioms pin_misses
end Paper7.PermissionUniversalLayout
