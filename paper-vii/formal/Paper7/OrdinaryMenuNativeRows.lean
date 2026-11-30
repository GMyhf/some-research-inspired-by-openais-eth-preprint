import Paper7.OrdinaryMenuGenuineTarget
import Paper7.AlgebraPermissionExposedParameterField

/-! Every matrix row in the native one-count query is printed from its
actual physical seat and the original field/mode header. The anonymous
packet identifier cancels from both the row and the column port list. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native
open SourceSeats SourceFormula NativePackets NativeNetwork NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical MainUniform.Numbers NativeDfsActive NativeDfsLagrange.Original OrdinaryMenuProbe
open PermissionModulusSchedule NativeDfsLeaf NativePublicNumbers CircuitEncoding.Code GlobalLayout.CatalogWriter
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
abbrev L (n:Native):=2^n.l.a
theorem geo:Prints src (Probe.Data.source∘Native.d):=(copy src).second.first
theorem ext:Num src (fun n=>degree n.d.s):=
  ((geo.then_ (Probe.field_n.reindex Native.d)).successor).congr (fun n=>congrArg tally (dim n.d.s).symm)
theorem header_:Prints src (OrdinaryMenuProbe.Target.header∘q):=by
  let M:=widths.2.2
  let w:=geo.then_ ((Probe.fixed 1).reindex Native.d)
  let ell:=geo.then_ ((Probe.fixed 2).reindex Native.d)
  exact (Capped.totalize (plus M.computes M.computes)).both (w.both (ell.both ext))
theorem dimensions:Prints src (fun n=>tuple ![n.d.s,n.d.w,n.d.ell]):=by
  apply tuple_written;intro i;fin_cases i
  · exact geo.then_ ((Probe.fixed 0).reindex Native.d)
  · exact geo.then_ ((Probe.fixed 1).reindex Native.d)
  · exact geo.then_ ((Probe.fixed 2).reindex Native.d)
abbrev baseSeat(v:Edge):SeatFiles.Entry:=(entry (edge v)).ent
abbrev rec_(v:Edge):=v.1.q.edge v.2
def cols_(q:Edge):=q.1.L
abbrev Column:=At cols_
def col_(q:Column):=(rec_ q.1).col q.2
theorem same_row(v:Edge):(rec_ v).i.val=(baseSeat v).z.2.val:=by
  exact congrArg Fin.val (row_name _ _ _ _ _ _ _ _ _ _ _)
theorem column_ord(v:Column):(col_ v).val=v.2.val+v.1.1.L*(baseSeat v.1).page:=by
  have c:=column_name (sideOwner v.1.1.l.p.F) (rows v.1.1.l.p) (cols v.1.1.l.p)
    (places v.1.1.l.p) v.1.1.l.variables v.1.1.l.pos v.1.1.l.room v.1.1.d v.1.1.T v.1.1.t v.1.2 v.2
  exact c
theorem chart_:Prints edgeSrc (SeatFiles.Entry.source∘baseSeat):=edge_raw.then_ (unpack.first.reindex edge)
theorem columns: Num edgeSrc cols_:=chart_.then_ (SeatFiles.Entry.fields_.2.2.2.reindex baseSeat)
theorem names_:Prints edgeSrc (Affine.names∘rec_):=by
  let S:=WordClass.Physical.indexed edgeSrc cols_
  let h:Num S (fun q:Column=>(baseSeat q.1).page):=(copy S).first.then_ ((chart_.then_ (SeatFiles.Entry.page_file.reindex baseSeat)).reindex Sigma.fst)
  let L:Num S (fun q:Column=>q.1.1.L):=(copy S).first.then_ (columns.reindex Sigma.fst)
  exact frames (fun (v:Edge) j=>tally ((rec_ v).col j).val) columns
    ((Capped.totalize (plus (copy S).second.computes (mul L.computes h.computes))).congr
      (fun q=>congrArg tally (column_ord q).symm))
def slotFile (v:Edge):=field (v.1.l.a+1) (baseSeat v).z.2.val
theorem indices_:Prints edgeSrc (Affine.rowIndexFile∘rec_):=by
  let W:=chart_.then_ (SeatFiles.Entry.fields_.1.reindex baseSeat)
  let row:=chart_.then_ (SeatFiles.Entry.slot.reindex baseSeat)
  have bound(v:Edge):2^v.1.l.a≤2^(v.1.l.a+1):=Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have first:=binaryId edgeSrc (fun v:Edge=>v.1.l.a+1) (fun v=>(baseSeat v).z.2.val) W.successor row
    (fun v=>(baseSeat v).z.2.isLt.trans_le (bound v))
  let S:=WordClass.Physical.indexed edgeSrc cols_
  have tail:=binaryId S (fun v:Column=>v.1.1.l.a+1) (fun v=>v.2.val)
    ((copy S).first.then_ (W.successor.reindex Sigma.fst)) (copy S).second (fun v=>v.2.isLt.trans_le (bound v.1))
  let words:=fun (v:Edge)(i:Fin (cols_ v))=>field (v.1.l.a+1) i.val
  apply (first.append (ChoiceGrid.collect edgeSrc cols_ words columns tail)).congr
  intro v;rw [PermissionExposedParameterField.field_reverse _ _ ((baseSeat v).z.2.isLt.trans_le (bound v))]
  unfold Affine.rowIndexFile
  change _++_=((BitStream.low _ (rec_ v).i.val []).reverse)++_
  rw [same_row]
  apply congrArg (fun tail:List Bool=>(BitStream.low (v.1.l.a+1) (baseSeat v).z.2.val []).reverse ++ tail)
  unfold NativeMoment.indexFile NativeMoment.blocks
  rw [←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro j _;change field _ j.val=(BitStream.low _ (if h:j.val<v.1.L then _ else _) []).reverse
  have below : j.val<v.1.L := j.isLt
  rw [dif_pos below]
  exact PermissionExposedParameterField.field_reverse _ _ (below.trans_le (bound v))
theorem records:Prints edgeSrc (Affine.spec∘rec_):=by
  let v:=fun q:Edge=>q.1
  let S:=copy edgeSrc;let old:=S.first
  let source:=old.then_ (geo.reindex v)
  let measure(j:Fin 4):=source.then_ ((Probe.fixed j).reindex (fun q:Edge=>q.1.d))
  let a:=chart_.then_ (SeatFiles.Entry.fields_.1.reindex baseSeat)
  have counts(j:Fin 7):Num edgeSrc (fun q=>(rec_ q).counts j):=by
    fin_cases j
    · exact measure 1
    · exact measure 2
    · exact source.then_ (Probe.field_n.reindex (fun q:Edge=>q.1.d))
    · exact a
    · exact columns
    · exact old.second.second
    · exact columns
  let row:=Capped.totalize (plus (old.then_ (widths.2.2.reindex v)).computes S.second.computes)
  exact ((tuple_written edgeSrc _ counts).both (indices_.both source)).both (names_.both (row.both (old.then_ (ext.reindex v))))
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.header_
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.records
