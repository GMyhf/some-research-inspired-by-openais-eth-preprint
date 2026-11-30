import Paper7.AlgebraPermissionDiagonalSlots
import Paper7.AlgebraPermissionUniversalPredecessor
import Paper7.AlgebraPermissionUniversalLayout

/-! The integral ordinary network on the whole pure-diagonal seating.
The labels and demand of every full class use the actual old row and
column owners and every added negative-unit variable. -/
namespace Paper7.PermissionDiagonalLayout
open SourceSeats ExposureSeats NativeNetwork ExposedOrdinary NativePackets SubdivisionSpin MenuRows ZeroMode
  PermissionDiagonalSeats
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "P" => positions γ ids align
local notation "Fill" => PermissionDiagonalSeats.Units γ ids
noncomputable abbrev Netw:=network own T (fun _:Fill=>false)
noncomputable def rowWord:V⊕(Fill×Bool)→Word (k+2) r:=
  Sum.elim (fun _=>γ) (fun v=>(cell (P (.inr v))).1)
noncomputable def colWord:E⊕Fill→Word (k+2) r:=
  Sum.elim (fun _=>γ) (fun u=>(cell (P (.inr (u,false)))).2)

omit [Fintype A] [Fintype U] [Fintype E] in
theorem old_cell (v:E×Bool):cell (P (.inl v))=(γ,γ):=by
  obtain ⟨u,rfl⟩:=align.surjective v
  rw [PermissionDiagonalSlots.hard,cell_rotate];exact PermissionUniversalSeats.cell_diag .. 

theorem labels (z:Seat (k+2) r b):
    (rowWord γ ids align ((Netw γ ids own T).left ((P).symm z)),
      colWord γ ids align ((Netw γ ids own T).right ((P).symm z)))=cell z:=by
  obtain ⟨q,rfl⟩:=(P).surjective z;rw [Equiv.symm_apply_apply]
  rcases q with v|⟨u,s⟩
  · rw [old_cell];rfl
  · cases s
    · rfl
    · exact Prod.ext rfl (columns γ ids align u).symm

noncomputable abbrev packing:=pack (Netw γ ids own T) (P).symm
noncomputable abbrev groups:=owners (Netw γ ids own T) (P).symm (rowWord γ ids align) (colWord γ ids align)
  (labels γ ids align own T) 0

theorem quota (c:Cell (k+2) r):Fintype.card {q:(Netw γ ids own T).E //
    (rowWord γ ids align ((Netw γ ids own T).left q),colWord γ ids align ((Netw γ ids own T).right q))=c}=b*4*2^(k+2):=by
  let Z:=Netw γ ids own T
  let e:{z:Seat (k+2) r b // cell z=c}≃{q:Z.E //
    (rowWord γ ids align (Z.left q),colWord γ ids align (Z.right q))=c}:=
    Equiv.subtypeEquiv (P).symm (fun z=>⟨fun h=>(labels γ ids align own T z).trans h,fun h=>(labels γ ids align own T z).symm.trans h⟩)
  exact (Fintype.card_congr e).symm.trans (class_size c)

theorem old_row (v:V):(groups γ ids align own T).rg (.inl v)=γ 0:=rfl
theorem old_col (v:E):(groups γ ids align own T).cg (.inl v)=γ 0:=rfl

theorem special_col (v:A⊕U):(groups γ ids align own T).cg (.inr (.inl v))=γ 0:=by
  change (cell (P (.inr (.inl v,false)))).2 0=γ 0
  rw [PermissionDiagonalSlots.special,cell_rotate,PermissionDiagonalSeats.page,PermissionUniversalSeats.cell_diag]

theorem special_row (v:A⊕U) (s:Bool):(groups γ ids align own T).rg (.inr (.inl v,s))=γ 0:=by
  change (cell (P (.inr (.inl v,s)))).1 0=γ 0
  rw [PermissionDiagonalSlots.special,cell_rotate,PermissionDiagonalSeats.page,PermissionUniversalSeats.cell_diag]

#print axioms labels
#print axioms quota
#print axioms special_row
end Paper7.PermissionDiagonalLayout
