import Paper7.FinitePrecisionMenuPowers

/-! Whole physical marker packets, embedded in a printed rectangular
template array. Slots are ordinary integers. The retained row and
column group of each slot is derived from the printed symbol bit. -/

namespace Paper7.MarkerGeometry

open FinitePrecision NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows MarkerBatch Finset
open scoped BigOperators

variable {a B d groups K:ℕ} {G:Layout a B} {L:TileMap G d groups} {s:Symbols B groups}

structure Placement (L:TileMap G d groups) (s:Symbols B groups) (K:ℕ) where
  packet : (Fin K × Batch a) ↪ Fin B
  rowFull : ∀k v,Function.Surjective (G.rowSlot (packet (k,v)))
  colFull : ∀k v,Function.Surjective (G.colSlot (packet (k,v)))
  template : Fin K→Bool→Fin groups
  orientation : ∀k v,s (packet (k,v))=template k

variable (M:Placement L s K) (lab:Printed L s)

def rowGroup (k:Fin K) (x:Fin (2^a)) := M.template k (!(digit d x.val))
def colGroup (k:Fin K) (x:Fin (2^a)) := M.template k (digit d x.val)

abbrev RowSlots (g:Fin groups) := {w:Fin K×Fin (2^a) // rowGroup M w.1 w.2=g}
abbrev ColSlots (g:Fin groups) := {w:Fin K×Fin (2^a) // colGroup M w.1 w.2=g}

include lab in
theorem row_exists {g:Fin groups} (w:RowSlots M g) (v:Batch a) :
    ∃i:Fin (L.rows (M.packet (w.val.1,v)) g),
      G.rowSlot _ (L.rowAt _ ⟨g,i⟩)=w.val.2 := by
  obtain ⟨i,hi⟩:=M.rowFull w.val.1 v w.val.2
  obtain ⟨⟨h,j⟩,rfl⟩:=(L.rowAt _).surjective i
  have own:=lab.row (M.packet (w.val.1,v)) h j
  rw [hi,M.orientation] at own
  have e:h=g:=own.trans w.property
  cases e;exact ⟨j,hi⟩

include lab in
theorem col_exists {g:Fin groups} (w:ColSlots M g) (v:Batch a) :
    ∃j:Cols L (M.packet (w.val.1,v)) g,
      G.colSlot _ (L.colAt _ ⟨g,j.1,j.2⟩)=w.val.2 := by
  obtain ⟨i,hi⟩:=M.colFull w.val.1 v w.val.2
  obtain ⟨⟨h,r,j⟩,rfl⟩:=(L.colAt _).surjective i
  have phy:=L.physical (M.packet (w.val.1,v)) h r j
  rw [hi] at phy
  have rd : digit d w.val.2.val=digit d r.val:=by
    simp only [digit,phy,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  have own:=lab.col (M.packet (w.val.1,v)) h r j
  rw [src,M.orientation,←rd] at own
  have e:h=g:=own.trans w.property
  cases e;exact ⟨⟨r,j⟩,hi⟩

noncomputable def rowIndex {g:Fin groups} (w:RowSlots M g) (v:Batch a) :=
  (row_exists M lab w v).choose
noncomputable def colIndex {g:Fin groups} (w:ColSlots M g) (v:Batch a) :=
  (col_exists M lab w v).choose

theorem row_slot {g:Fin groups} (w:RowSlots M g) (v:Batch a) :
    G.rowSlot _ (L.rowAt _ ⟨g,rowIndex M lab w v⟩)=w.val.2 :=
  (row_exists M lab w v).choose_spec

theorem col_slot {g:Fin groups} (w:ColSlots M g) (v:Batch a) :
    G.colSlot _ (L.colAt _ ⟨g,(colIndex M lab w v).1,(colIndex M lab w v).2⟩)=w.val.2 :=
  (col_exists M lab w v).choose_spec

noncomputable def realRow {g:Fin groups} (wv:RowSlots M g×Batch a) : (p:Fin B)×Fin (L.rows p g) :=
  ⟨M.packet (wv.1.val.1,wv.2),rowIndex M lab wv.1 wv.2⟩

theorem realRow_injective {g:Fin groups} : Function.Injective (realRow M lab (g:=g)) := by
  intro u v e
  have hp:=M.packet.injective (congrArg Sigma.fst e)
  have hk : u.1.val.1=v.1.val.1:=(Prod.mk.inj hp).1
  have hv : u.2=v.2:=(Prod.mk.inj hp).2
  have xy:=congrArg (fun h:(p:Fin B)×Fin (L.rows p g)=>G.rowSlot h.1 (L.rowAt h.1 ⟨g,h.2⟩)) e
  change G.rowSlot _ (L.rowAt _ ⟨g,rowIndex M lab u.1 u.2⟩)=
    G.rowSlot _ (L.rowAt _ ⟨g,rowIndex M lab v.1 v.2⟩) at xy
  rw [row_slot,row_slot] at xy
  exact Prod.ext (Subtype.ext (Prod.ext hk xy)) hv

theorem active_ne_zero (t:Word (a+1)) (active:Active d t) : node (origin a) t≠0 := by
  obtain ⟨k,hk⟩:=active
  rw [hk];exact mul_ne_zero (by positivity) (by omega)

include lab in
theorem inside_owner (small:d<a) (t:Word (a+1)) (active:Active d t) {g:Fin groups}
    (w:RowSlots M g) (y:Fin (2^a)) (hit:node (origin a) t=(y.val:ℤ)-w.val.2.val) :
    colGroup M w.val.1 y=g := by
  let v:Batch a:=0
  let h:=colGroup M w.val.1 y
  let c:ColSlots M h:=⟨(w.val.1,y),rfl⟩
  let j:=colIndex M lab c v
  apply MenuRows.matching_group L s small t lab active (M.packet (w.val.1,v)) g h (rowIndex M lab w v) j.1 j.2
  rw [show G.colSlot _ (L.colAt _ ⟨h,j.1,j.2⟩)=y from col_slot M lab c v,row_slot]
  exact hit

noncomputable def rowSpin {g:Fin groups} (X:Bits L g) (w:RowSlots M g) (v:Batch a) :=
  X.1 (M.packet (w.val.1,v)) (rowIndex M lab w v)

noncomputable def colSpin {g:Fin groups} (X:Bits L g) (w:ColSlots M g) (v:Batch a) :=
  X.2 (M.packet (w.val.1,v)) (colIndex M lab w v).1 (colIndex M lab w v).2

theorem inside_shift (t:Word (a+1)) {g:Fin groups} (X:Bits L g) (w:RowSlots M g)
    (y:Fin (2^a)) (hit:node (origin a) t=(y.val:ℤ)-w.val.2.val) (own:colGroup M w.val.1 y=g) (v:Batch a) :
    MenuRows.shifted L t (M.packet (w.val.1,v)) g (rowIndex M lab w v)
      (packetBits L g X (M.packet (w.val.1,v))).2=colSpin M lab X ⟨(w.val.1,y),own⟩ v := by
  apply MenuRows.shifted_hit
  rw [MenuRows.Hit,col_slot M lab (⟨(w.val.1,y),own⟩:ColSlots M g) v,row_slot]
  exact hit

theorem outside_shift (t:Word (a+1)) {g:Fin groups} (X:Bits L g) (w:RowSlots M g)
    (outside:∀y:Fin (2^a),node (origin a) t≠(y.val:ℤ)-w.val.2.val) (v:Batch a) :
    MenuRows.shifted L t (M.packet (w.val.1,v)) g (rowIndex M lab w v)
      (packetBits L g X (M.packet (w.val.1,v))).2=false := by
  apply MenuRows.shifted_missing
  intro j
  rw [MenuRows.Hit,row_slot]
  exact outside _

#print axioms realRow_injective
#print axioms inside_owner
#print axioms inside_shift
#print axioms outside_shift

end Paper7.MarkerGeometry
