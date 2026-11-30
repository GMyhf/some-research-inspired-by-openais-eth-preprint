import Paper7.AlgebraPermissionUniversalRouting
import Paper7.AlgebraSeatedNetwork

/-! A signed predecessor read and the absent read at the first physical
seat of a packet. These statements use the actual row and column
wire bijections of an arbitrary fully occupied source array. -/
namespace Paper7.PermissionUniversalPredecessor
open SourceSeats NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SubdivisionSpin
  ZeroMode MenuRows MeshRatio
attribute [local instance] Classical.propDecidable
variable {a r b:ℕ} {R:Type} [CommRing R] (N:Net R) (place:N.E≃Seat a r b)

omit [CommRing R] in
theorem reads {x y:N.E} {p:Page a r b} {i j:Slot a} (hx:place x=(p,i)) (hy:place y=(p,j))
    (next:i.val=j.val+1):Reads (pack N place.symm) (prev a) x (N.right y):=by
  let q:Fin (SourceSeats.pages a r b):=(SourceSeats.page a r b).symm p
  refine ⟨q,i,j,?_,?_,?_⟩
  · change place.symm (SourceSeats.page _ _ _ q,i)=x
    rw [show SourceSeats.page _ _ _ q=p from Equiv.apply_symm_apply ..];exact place.symm_apply_eq.mpr hx.symm
  · apply congrArg N.right;change place.symm (SourceSeats.page _ _ _ q,j)=y
    rw [show SourceSeats.page _ _ _ q=p from Equiv.apply_symm_apply ..];exact place.symm_apply_eq.mpr hy.symm
  · rw [prev_node];change -1=(j.val:ℤ)-(i.val:ℤ);omega

variable (O:Ownership (pack N place.symm) d r)

omit [CommRing R] in
theorem beginning (g:Fin r) (e:N.E) (first:(place e).2.val=0) (hg:O.rg (N.left e)=g) (x:ColBits O.tiles g):
    rowEmbed (pack N place.symm) O g (route O.tiles (prev a) g x) e=false:=by
  let F:=pack N place.symm
  obtain ⟨p,q,i,he⟩:=row_rep F O e
  have eq:q=g:=(O.row_in p q i).symm.trans (he ▸ hg)
  subst q
  have ref:=congrArg place he.symm
  change place (place.symm (SourceSeats.page a r b p,O.tiles.rowAt p ⟨g,i⟩))=_ at ref
  rw [Equiv.apply_symm_apply] at ref
  have val:=congrArg (fun z:Seat a r b=>z.2.val) ref
  change (O.tiles.rowAt p ⟨g,i⟩).val=(place e).2.val at val
  rw [he,row_physical];apply shifted_missing;intro j hj
  change node (origin a) (prev a)=((O.tiles.colAt p ⟨g,j.1,j.2⟩).val:ℤ)-((O.tiles.rowAt p ⟨g,i⟩).val:ℤ) at hj
  rw [prev_node] at hj;omega

#print axioms reads
#print axioms beginning
end Paper7.PermissionUniversalPredecessor
