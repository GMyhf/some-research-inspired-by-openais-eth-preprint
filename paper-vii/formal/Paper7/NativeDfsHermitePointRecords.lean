import Paper7.NativeDfsTaylorRows
/-! An arbitrary original Hermite parent and any of its retained
points can provide a complete contiguous coefficient file for the
shared ordinary row writer. No graph-chooser state is required. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table.PointRecords
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeMesh NativeBudget
open NativeDfsOrigin.Table FinitePrecision PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Input_ where
  parent:Parent
  t:Points parent.a parent.u
  xs:ℕ→ℕ→FinitePrecision.Word (parent.p+extra parent.M t)

def Input_.q (i:Input_):ℕ:=count (height i.parent.M i.parent.u) i.t
def Input_.w (i:Input_):ℕ:=i.parent.p+extra i.parent.M i.t
def Input_.v (i:Input_):Fin 11→ℕ:=
  let h:=i.parent
  ![h.M,2^h.a,h.a,h.u,height h.M h.u,h.p,h.C,i.t.val.val,0,i.q,i.w]
def Input_.row (i:Input_) (j:Fin i.q):Entry i.parent:=⟨⟨i.t,j⟩,i.xs j.val⟩
def Input_.source (i:Input_):Word:=Fields.bits (RawFamily.binarySource (by decide:11≤252) i.v (Rows.contents i.v i.xs))
def Input_.records (i:Input_):List (Entry i.parent):=List.ofFn i.row

theorem numbers (i:Input_) (j:Fin i.q):Rows.args i.v j.val=(i.row j).params:=by funext k;fin_cases k <;>rfl

theorem exact_records (i:Input_):Rows.records i.v i.xs=recordFile i.records:=by
  rw [record_flat,Input_.records,List.ofFn_eq_map,List.flatMap_map]
  change (List.range i.q).flatMap _=_
  rw [←List.map_coe_finRange i.q,List.flatMap_map]
  apply List.flatMap_congr;intro j _
  exact congrArg (fun xs=>Files.pair xs []) (entry_record (i.row j) i.v i.xs j.val (numbers i j) rfl)

theorem point_records:Prints Input_.source (fun i=>recordFile i.records):=by
  obtain ⟨D,o,F,A,d,clock,out⟩:=Rows.ordinary
  exact (copy Input_.source).raw clock (fun i=>(out i.v i.xs).trans (exact_records i))

theorem append_records {q:Parent} (xs ys:List (Entry q)):
    recordFile (xs++ys)=recordFile xs++recordFile ys:=by
  simp only [record_flat,List.flatMap_append]

theorem flatten_records {q:Parent} (entries:List (List (Entry q))):
    recordFile entries.flatten=entries.flatMap recordFile:=by
  induction entries with
  | nil=>rfl
  | cons x xs ih=>rw [List.flatten_cons,append_records,ih,List.flatMap_cons]

end Paper7.NativeDfsOrigin.Table.PointRecords
#print axioms Paper7.NativeDfsOrigin.Table.PointRecords.point_records
