import Paper7.OrdinaryMenuBoundaryGenuine
import Paper7.OrdinaryMenuBoundaryColumnNumbers
import Paper7.AlgebraPermissionExposedParameterField

/-! Complete matrix rows of the positive-only placement. Their column
pointers use the very same packet as the physical root, including at
the two designated extremes. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
open OrdinaryMenuCore.Padded LiteralFiles SourceSeats SourceFormula NativePackets NativeNetwork NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical MainUniform.Numbers NativeDfsActive NativeDfsLagrange.Original OrdinaryMenuProbe
open PermissionModulusSchedule NativeDfsLeaf NativePublicNumbers CircuitEncoding.Code GlobalLayout.CatalogWriter
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
abbrev L (n:Physical):=2^ar n.p
theorem geo:Prints raw (Probe.Data.source∘Physical.d):=(copy raw).second.first
theorem ext:Num raw (fun n=>degree n.d.s):=
  ((geo.then_ (Probe.field_n.reindex Physical.d)).successor).congr (fun n=>congrArg tally (dim n.d.s).symm)
theorem header_:Prints raw (OrdinaryMenuProbe.Target.header∘obj):=by
  let M:=widths.2.2
  let w:=geo.then_ ((Probe.fixed 1).reindex Physical.d)
  let ell:=geo.then_ ((Probe.fixed 2).reindex Physical.d)
  exact (Capped.totalize (plus M.computes M.computes)).both (w.both (ell.both ext))
theorem dimensions:Prints raw (fun n=>tuple ![n.d.s,n.d.w,n.d.ell]):=by
  apply tuple_written;intro i;fin_cases i
  · exact geo.then_ ((Probe.fixed 0).reindex Physical.d)
  · exact geo.then_ ((Probe.fixed 1).reindex Physical.d)
  · exact geo.then_ ((Probe.fixed 2).reindex Physical.d)
abbrev baseSeat(v:Port):SeatFiles.Entry:=(slot v).geo
abbrev rec_(v:Port):=v.1.obj.edge v.2
def cols_(q:Port):=q.1.L
abbrev Column:=At cols_
def col_(q:Column):=(rec_ q.1).col q.2
theorem same_row(v:Port):(rec_ v).i.val=(baseSeat v).z.2.val:=
  congrArg Fin.val (Boundary.row_name (sideOwner v.1.p.F) (rows v.1.p) (cols v.1.p) (places v.1.p)
    (NamedD.nodes v.1.p.F (Order.fin v.1.p.n)) v.1.active v.1.scarce v.1.d v.1.table_ v.1.t v.2)
attribute [local irreducible] Boundary.placement SourceFormula.physicalTable
set_option maxHeartbeats 650000 in
theorem column_ord(v:Column):(col_ v).val=v.2.val+v.1.1.L*(baseSeat v.1).page:=by
  let n:Physical:=v.1.1
  let i:Fin n.obj.m:=v.1.2
  let j:Fin (2^ar n.p):=v.2
  change ((n.obj.edge i).col j).val=j.val+2^ar n.p*(Boundary.placeEntry (ar n.p) (copies_ n.p) i).page
  exact Boundary.numeric_pointer (sideOwner n.p.F) (rows n.p) (cols n.p) (places n.p)
    (NamedD.nodes n.p.F (Order.fin n.p.n)) n.active n.scarce n.d n.table_ n.t i j
theorem chart_:Prints port (SeatFiles.Entry.source∘baseSeat):=
  source_.then_ (Slot.geometry.reindex slot)
theorem columns: Num port cols_:=chart_.then_ (SeatFiles.Entry.fields_.2.2.2.reindex baseSeat)
set_option maxHeartbeats 650000 in
theorem names_:Prints port (Affine.names∘rec_):=by
  let S:=WordClass.Physical.indexed port cols_
  let h:Num S (fun q:Column=>(baseSeat q.1).page):=(copy S).first.then_ ((chart_.then_ (SeatFiles.Entry.page_file.reindex baseSeat)).reindex Sigma.fst)
  let L:Num S (fun q:Column=>q.1.1.L):=(copy S).first.then_ (columns.reindex Sigma.fst)
  exact Boundary.read_names port rec_ columns
    ((Capped.totalize (plus (copy S).second.computes (mul L.computes h.computes))).congr
      (fun q=>congrArg tally (column_ord q).symm))
def slotFile (v:Port):=field (ar v.1.p+1) (baseSeat v).z.2.val
theorem indices_:Prints port (Affine.rowIndexFile∘rec_):=by
  let W:=chart_.then_ (SeatFiles.Entry.fields_.1.reindex baseSeat)
  let row:=chart_.then_ (SeatFiles.Entry.slot.reindex baseSeat)
  have bound(v:Port):2^ar v.1.p≤2^(ar v.1.p+1):=Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have first:=binaryId port (fun v:Port=>ar v.1.p+1) (fun v=>(baseSeat v).z.2.val) W.successor row
    (fun v=>(baseSeat v).z.2.isLt.trans_le (bound v))
  let S:=WordClass.Physical.indexed port cols_
  have tail:=binaryId S (fun v:Column=>ar v.1.1.p+1) (fun v=>v.2.val)
    ((copy S).first.then_ (W.successor.reindex Sigma.fst)) (copy S).second (fun v=>v.2.isLt.trans_le (bound v.1))
  let words:=fun (v:Port)(i:Fin (cols_ v))=>field (ar v.1.p+1) i.val
  apply (first.append (ChoiceGrid.collect port cols_ words columns tail)).congr
  intro v;rw [PermissionExposedParameterField.field_reverse _ _ ((baseSeat v).z.2.isLt.trans_le (bound v))]
  unfold Affine.rowIndexFile
  change _++_=((BitStream.low _ (rec_ v).i.val []).reverse)++_
  rw [same_row]
  apply congrArg (fun tail:List Bool=>(BitStream.low (ar v.1.p+1) (baseSeat v).z.2.val []).reverse ++ tail)
  unfold NativeMoment.indexFile NativeMoment.blocks
  rw [←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro j _;change field _ j.val=(BitStream.low _ (if h:j.val<v.1.L then _ else _) []).reverse
  have below:j.val<v.1.L:=j.isLt
  rw [dif_pos below]
  exact PermissionExposedParameterField.field_reverse _ _ (below.trans_le (bound v))
theorem records:Prints port (Affine.spec∘rec_):=by
  let v:=fun q:Port=>q.1
  let S:=copy port;let old:=S.first
  let source:=old.then_ (geo.reindex v)
  let measure(j:Fin 4):=source.then_ ((Probe.fixed j).reindex (fun q:Port=>q.1.d))
  let a:=chart_.then_ (SeatFiles.Entry.fields_.1.reindex baseSeat)
  have counts(j:Fin 7):Num port (fun q=>(rec_ q).counts j):=by
    fin_cases j
    · exact measure 1
    · exact measure 2
    · exact source.then_ (Probe.field_n.reindex (fun q:Port=>q.1.d))
    · exact a
    · exact columns
    · exact old.second.second
    · exact columns
  let row:=Capped.totalize (plus (old.then_ (widths.2.2.reindex v)).computes S.second.computes)
  exact ((tuple_written port _ counts).both (indices_.both source)).both (names_.both (row.both (old.then_ (ext.reindex v))))
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.header_
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.records
