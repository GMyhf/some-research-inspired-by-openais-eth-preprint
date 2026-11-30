import Paper7.FinitePrecisionSignedUnits

/-! From a placement of *wires* of an ordinary padded graph to the
power of two dividing its genuine child contraction. The only wiring
equations required are the row positions of its ordinary ports. Their
matching column positions and all support constraints are derived. -/

namespace Paper7.MarkerHost

open FinitePrecision NativePackets NativeTiles NativeNetwork NativeCauchy ModeLabels SelectedRows
  SelectedPacket SelectedRecurrence MarkerBatch MarkerGeometry MenuRows Finset
open scoped BigOperators

variable {a B d groups K n:ℕ} {R:Type} [CommRing R] {N:Net R}
  {s:Symbols B groups} (F:Packing (host N K a) a B) (O:Ownership F d groups)
  (M:Placement O.tiles s K) (lab:Printed O.tiles s)

/-- A witness identifies each designated physical port with an actual
wire of the signed padding. The graph uses its original incidence at
both ends. -/
def Realizes := ∀(g:Fin groups) (w:RowSlots M g) (v:Batch a),
  F.rowWire ⟨M.packet (w.val.1,v),O.tiles.rowAt _ ⟨g,rowIndex M lab w v⟩⟩=
    Sum.inr (port w.val.1 w.val.2 v)

theorem col_wire (real:Realizes F O M lab) {g:Fin groups} (c:ColSlots M g) (v:Batch a) :
    F.colWire ⟨M.packet (c.val.1,v),O.tiles.colAt _ ⟨g,(colIndex M lab c v).1,(colIndex M lab c v).2⟩⟩=
      Sum.inr (port c.val.1 c.val.2 v) := by
  let h:=rowGroup M c.val.1 c.val.2
  let w:RowSlots M h:=⟨c.val,rfl⟩
  let p:=M.packet (c.val.1,v)
  let r:=O.tiles.rowAt p ⟨h,rowIndex M lab w v⟩
  let j:=O.tiles.colAt p ⟨g,(colIndex M lab c v).1,(colIndex M lab c v).2⟩
  have eq:F.M.mate p r=j:=by
    apply F.P.col_inj
    rw [F.M.identifies]
    exact (row_slot M lab w v).trans (col_slot M lab c v).symm
  change F.colWire ⟨p,j⟩=_
  rw [←eq,F.aligns];exact real h w v

private theorem live_row {g:Fin groups} (X:Bits O.tiles g)
    (nz:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0) (v:(host N K a).V) (own:O.rg v=g) :
    (host N K a).lval v (rowEmbed F O g X.1)≠0 := by
  intro h;apply nz
  have zero : retainedRow F O g X.1=0:=prod_eq_zero (mem_univ (⟨v,own⟩:{c // O.rg c=g})) h
  rw [inherited,zero,zero_mul]

private theorem live_col {g:Fin groups} (X:Bits O.tiles g)
    (nz:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0) (v:(host N K a).W) (own:O.cg v=g) :
    (host N K a).rval v (colEmbed F O g X.2)≠0 := by
  intro h;apply nz
  have zero : retainedCol F O g X.2=0:=prod_eq_zero (mem_univ (⟨v,own⟩:{c // O.cg c=g})) h
  rw [inherited,zero,mul_zero]

theorem old_pins (real:Realizes F O M lab) {g:Fin groups} (X:Bits O.tiles g)
    (nz:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0) (w:RowSlots M g) :
    Pins (encode w.val.2) (fun v=>bval (rowSpin M lab X w v)) := by
  intro b p hp
  let v:Batch a:=(b,p)
  let wire:=port w.val.1 w.val.2 v
  let packet:=M.packet (w.val.1,v)
  let idx:=rowIndex M lab w v
  have he:=real g w v
  have own:=O.row_in packet g idx
  rw [show F.rowWire ⟨packet,O.tiles.rowAt packet ⟨g,idx⟩⟩=Sum.inr wire from he] at own
  have alive:=live_row F O X nz (Sum.inr wire) own
  have phys:=row_physical F O g X.1 packet idx
  rw [show F.rowWire ⟨packet,O.tiles.rowAt packet ⟨g,idx⟩⟩=Sum.inr wire from he] at phys
  change (if wire.2 then (if rowEmbed F O g X.1 (Sum.inr wire)=polarity wire.1 then (1:R) else 0) else 1)≠0 at alive
  have yes:wire.2=true:=by simp [wire,v,port,hp]
  rw [yes,if_pos rfl,phys] at alive
  have spin:X.1 packet idx=polarity wire.1:=by by_contra bad;exact alive (if_neg bad)
  exact (congrArg bval spin).trans (pins_polarity w.val.1 w.val.2 b p hp)

theorem old_equalities (real:Realizes F O M lab) {g:Fin groups} (X:Bits O.tiles g)
    (nz:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0) (c:ColSlots M g) :
    Equalities (encode c.val.2) (fun v=>bval (colSpin M lab X c v)) := by
  intro b p
  let v:Batch a:=(b,p)
  let w:Batch a:=(b,p+u (encode c.val.2))
  let i:=port c.val.1 c.val.2 v
  let j:=port c.val.1 c.val.2 w
  have same:j.1=i.1:=same_column .. 
  have flip:j.2=(!i.2):=end_toggle ..
  have own:=O.col_in (M.packet (c.val.1,v)) g (colIndex M lab c v).1 (colIndex M lab c v).2
  rw [col_wire F O M lab real c v] at own
  have alive:=live_col F O X nz (Sum.inr i.1) own
  change (if colEmbed F O g X.2 (Sum.inr (i.1,false))=colEmbed F O g X.2 (Sum.inr (i.1,true)) then (1:R) else 0)≠0 at alive
  have eq:colEmbed F O g X.2 (Sum.inr (i.1,false))=colEmbed F O g X.2 (Sum.inr (i.1,true)):=by
    by_contra h;exact alive (if_neg h)
  have phys (q:Batch a) : colEmbed F O g X.2 (Sum.inr (port c.val.1 c.val.2 q))=colSpin M lab X c q := by
    rw [←col_wire F O M lab real c q]
    exact col_physical F O g X.2 _ (colIndex M lab c q).1 (colIndex M lab c q).2
  apply congrArg bval
  rw [←phys v,←phys w]
  change colEmbed F O g X.2 (Sum.inr (i.1,i.2))=colEmbed F O g X.2 (Sum.inr (j.1,j.2))
  rw [same,flip]
  cases i.2
  · exact eq
  · exact eq.symm

theorem actual_return (real:Realizes F O M lab) (small:d<a) (t:Word (a+1)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active d t) (β:Address s d n) (g:Fin groups) :
    (2:R)^(Fintype.card (RowSlots M g)*Fintype.card (Batch a)/8)∣contraction (childNet s small t z F O β g) := by
  rw [child_value]
  apply group_power O.tiles s small t z φ lab active
  intro X nz
  let old:=inherited O.tiles (retainedRow F O) (retainedCol F O)
  have cr:clauseRows (R:=R) M lab X=1:=by
    apply prod_eq_one;intro w _;apply prod_eq_one;intro v _
    exact if_neg (fun ⟨c,ne⟩=>ne (old_pins F O M lab real X nz w v.1 v.2 c))
  have qc:equalityCols (R:=R) M lab X=1:=by
    apply prod_eq_one;intro w _;apply prod_eq_one;intro v _
    exact if_neg (fun ⟨_,ne⟩=>ne ((bval_equal ..).mp (old_equalities F O M lab real X nz w v.1 v.2)))
  have nt:marked M lab old g X≠0:=by simpa [marked,cr,qc,old] using nz
  have h:=total_lower M lab small t active nt
  omega

#print axioms old_pins
#print axioms old_equalities
#print axioms actual_return

end Paper7.MarkerHost
