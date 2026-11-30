import RawRaggedGeometry
import ComputedHeader

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical (cpTuple cpInput row)

def LegalClauseBank.geometryFields (a : LegalClauseBank) : Fin 5 → Nat :=
  ![a.geometry.data.records.length+a.n,a.geometry.L+a.n,a.geometry.R+a.n,a.n+1,1]

private theorem sum_printer {I : Type} {src : I → Word} {x y : I → Nat}
    (a : Computes src (fun i=>tally (x i))) (b : Computes src (fun i=>tally (y i))) :
    Computes src (fun i=>tally (x i+y i)) :=
  (a.append b).congr (fun i=>by rw [tally,tally,tally,List.replicate_add])

theorem physical_ragged_header :
    Computes LegalClauseBank.source (fun a=>tuple a.geometryFields) := by
  let src := LegalClauseBank.source
  let p := copy src
  have ctx :
      Prints src (fun a=>pair (cpTuple a.n a.rows.length a.k)
        (pair (SharpUpper.Canonical.serial (a.rows.map row)) (List.replicate a.n false))) :=
    p.congr (fun a=>cpInput_row_record_bank a.n a.k a.rows)
  have fields := ctx.first.congr (fun a=>show cpTuple a.n a.rows.length a.k =
    pair (tally a.n) (pair (tally a.rows.length) (pair (tally a.k) [])) from rfl)
  let n := fields.first.computes
  have occ := physical_packed_stream.then_ (count_framed_records.reindex (fun a : LegalClauseBank=>
    a.packedRecords.records.map OccurrenceRecords.pack))
  have E : Computes src (fun a=>tally a.geometry.data.records.length) :=
    occ.congr (fun a=>by rw [Function.comp_apply,List.length_map];rfl)
  have length_ := physical_all_rows.then_ (count_framed_records.reindex
    (fun a : LegalClauseBank=>a.allRows.map serial))
  have L : Computes src (fun a=>tally a.geometry.L) :=
    length_.congr (fun a=>by rw [Function.comp_apply,List.length_map];rfl)
  have keys := physical_packed_stream.then_ (dictionary_from_packed.reindex LegalClauseBank.packedRecords)
  have R : Computes src (fun a=>tally a.geometry.R) :=
    keys.then_ (count_framed_records.reindex (fun a : LegalClauseBank=>a.packedRecords.keys.dedup))
  apply tuple_computes src 5 LegalClauseBank.geometryFields
  intro i
  fin_cases i
  · exact sum_printer E n
  · exact sum_printer L n
  · exact sum_printer R n
  · exact sum_printer n (constant src (tally 1)).computes
  · exact (constant src (tally 1)).computes

#print axioms physical_ragged_header
end
end SharpETH.Fixed.Producer
