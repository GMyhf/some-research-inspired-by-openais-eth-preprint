import AllRaggedRows
import FramedFlattenOwner
import PreparedGeometry

/-! Real physical graph bank from eligible nontrivial canonical ragged CNF,
independent of the separate local callback descriptor emitter. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (cpInput cpTuple row)

def row_occurrences (rows : List (List Word)) : List (Nat × Word) :=
  (List.finRange rows.length).flatMap (fun j=>(rows.get j).map (fun w=>(j.val,w)))

theorem row_owner_bank_exact (a : OwnerRows) :
    NativeDfsBatch.collected a.chunk a.rows.length =
      serial ((row_occurrences a.rows).map OccurrenceRecords.pack) := by
  unfold NativeDfsBatch.collected row_occurrences
  rw [←List.map_coe_finRange a.rows.length,List.flatMap_map,List.map_flatMap]
  generalize List.finRange a.rows.length = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,serial_append,ih,OwnerRows.chunk,dif_pos i.isLt]
    unfold RowOwnerFrame.res
    rw [List.map_map]
    cases i
    rfl

theorem row_owners_fit (rows : List (List Word)) (r : Nat × Word)
    (hr : r∈row_occurrences rows) : r.1<rows.length := by
  unfold row_occurrences at hr
  obtain ⟨j,_,hu⟩ := List.mem_flatMap.mp hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
  exact j.isLt

theorem generated_rows_positive (a : LegalClauseBank) : 0<a.allRows.length := by
  have q : a.clauseRows.length=a.rows.length := by
    simp [LegalClauseBank.clauseRows]
  unfold LegalClauseBank.allRows
  rw [List.length_append,q]
  have h := a.mpos
  omega

theorem packed_rows_positive (a : LegalClauseBank) : 0<(row_occurrences a.allRows).length := by
  let j : Fin a.rows.length := ⟨0,a.mpos⟩
  let g : Fin a.allRows.length := ⟨0,generated_rows_positive a⟩
  have e : a.allRows.get g = (a.address j).a.keys := by
    change a.allRows[g.val] = _
    unfold LegalClauseBank.allRows LegalClauseBank.clauseRows
    rw [List.getElem_append_left (by simp [g,a.mpos]),List.getElem_map,List.getElem_finRange]
    rfl
  have present : 0<(a.allRows.get g).length := e ▸ external_keys_nonempty (a.address j)
  let w := (a.allRows.get g).get ⟨0,present⟩
  have h : (g.val,w)∈row_occurrences a.allRows := by
    apply List.mem_flatMap.mpr
    refine ⟨g,List.mem_finRange _,List.mem_map.mpr ⟨w,List.get_mem ..,rfl⟩⟩
  rcases List.mem_iff_getElem.mp h with ⟨i,hi,_⟩
  exact (Nat.zero_le i).trans_lt hi

def LegalClauseBank.packedRecords (a : LegalClauseBank) : OccurrenceRecords :=
  ⟨row_occurrences a.allRows,packed_rows_positive a⟩

theorem physical_packed_stream :
    Computes LegalClauseBank.source (fun a=>a.packedRecords.file) := by
  let a : LegalClauseBank → OwnerRows := fun i=>⟨i.allRows,generated_rows_positive i⟩
  exact (physical_all_rows.then_ (physical_flatten_owners.reindex a)).congr
    (fun i=>row_owner_bank_exact (a i))

def LegalClauseBank.geometry (a : LegalClauseBank) : PreparedGeometry :=
  ⟨a.packedRecords,a.allRows.length,a.n,a.npos,
    fun j=>row_owners_fit a.allRows (a.packedRecords.records.get j) (List.get_mem ..)⟩

theorem physical_ragged_geometry :
    Computes LegalClauseBank.source (fun a=>a.geometry.target) := by
  let src := LegalClauseBank.source
  let p := copy src
  have ctx :
      Prints src (fun a=>pair (cpTuple a.n a.rows.length a.k)
        (pair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    p.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := ctx.first.congr (fun a=>show cpTuple a.n a.rows.length a.k =
    pair (tally a.n) (pair (tally a.rows.length) (pair (tally a.k) [])) from rfl)
  have namedRows := physical_all_rows.then_ (count_framed_records.reindex
    (fun a : LegalClauseBank=>a.allRows.map serial))
  have len : Computes src (fun a=>tally a.allRows.length) :=
    namedRows.congr (fun a=>by rw [Function.comp_apply,List.length_map])
  exact (physical_packed_stream.both (len.both fields.first.computes)).then_
    (physical_prepared_geometry.reindex LegalClauseBank.geometry)

#print axioms row_owner_bank_exact
#print axioms physical_packed_stream
#print axioms physical_ragged_geometry
end
end SharpETH.Fixed.Producer
