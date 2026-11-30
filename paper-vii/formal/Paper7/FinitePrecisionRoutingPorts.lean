import Paper7.FinitePrecisionSubdivisionSpin
import Paper7.FinitePrecisionMenuPowers

/-! A routing certificate specifies only two actual wire addresses in
one packet and their numerical slot difference. Group locality and the
value seen by an old row follow from the retained physical ports. -/

namespace Paper7.SubdivisionSpin

open FinitePrecision NativeNetwork NativeTiles NativePackets NativeCauchy SelectedRows ModeLabels ZeroMode
  PersistedPorts MenuRows Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R:Type} [CommRing R] {a B d r:ℕ} {N:Net R} (F:Packing N a B) (O:Ownership F d r)

def Reads (t:Word (a+1)) (e:N.E) (w:N.W) : Prop :=
  ∃(p:Fin B) (i:Fin (F.P.rows p)) (j:Fin (F.P.cols p)),
    F.rowWire ⟨p,i⟩=e ∧ N.right (F.colWire ⟨p,j⟩)=w ∧
    node (origin a) t=(F.P.colSlot p j).val-(F.P.rowSlot p i).val

omit [CommRing R] in
theorem reads_owner (s:Symbols B r) (small:d<a) (t:Word (a+1)) (lab:Printed O.tiles s) (ac:Active d t)
    {e:N.E} {w:N.W} (h:Reads F t e w) : O.cg w=O.rg (N.left e) := by
  obtain ⟨p,i,j,rfl,rfl,matched⟩:=h
  obtain ⟨⟨g,i⟩,rfl⟩:=(O.tiles.rowAt p).surjective i
  obtain ⟨⟨k,b,j⟩,rfl⟩:=(O.tiles.colAt p).surjective j
  rw [O.col_in,O.row_in]
  exact matching_group O.tiles s small t lab ac p g k i b j matched

theorem physical_spin (D:Binary N) (s:Symbols B r) (small:d<a) (t:Word (a+1)) (lab:Printed O.tiles s)
    (ac:Active d t) {e:N.E} {w:N.W} (read:Reads F t e w) {g:Fin r} (belongs:O.rg (N.left e)=g)
    (x:Owned F O g→Bool) :
    rowEmbed F O g (route O.tiles t g (assign F O D (fun u=>x u.1))) e=
      x ⟨w,(reads_owner F O s small t lab ac read).trans belongs⟩ := by
  obtain ⟨p,i,j,rfl,rfl,matched⟩:=read
  obtain ⟨⟨h,i⟩,rfl⟩:=(O.tiles.rowAt p).surjective i
  obtain ⟨⟨k,b,j⟩,rfl⟩:=(O.tiles.colAt p).surjective j
  have he:h=g:=(O.row_in p h i).symm.trans belongs
  have ke:k=g:=(matching_group O.tiles s small t lab ac p h k i b j matched).trans he
  subst h;subst k
  rw [row_physical]
  change shifted O.tiles t p g i (fun j=>assign F O D (fun u=>x u.1) p j.1 j.2)=_
  rw [shifted_hit O.tiles t p g i _ ⟨b,j⟩ matched]
  apply congrArg x
  rfl

#print axioms physical_spin

end Paper7.SubdivisionSpin
