import CanonicalSerialMap
import CanonicalLiteralPrints
import CanonicalDimensionsPrints
import CanonicalListCount

namespace SharpUpper.Canonical
open Paper7.NativeDfsControl.Files
open Physical.CPCursor

theorem computes_row : Computes (encodeList unary) row :=
  (prints_list_count unary).computes.both (Loop.computes_serial_map 0 unary signed prints_signed.computes)

theorem computes_ragged_body : Computes body rowRecords :=
  Loop.computes_serial_map ([] : List Nat) (encodeList unary) row computes_row

theorem computes_cp_bytes (k : Nat) :
    Computes (fun a : Nat × Rows => source a.1 a.2) (fun a => cpInput a.1 k a.2) := by
  let input := fun a : Nat × Rows => source a.1 a.2
  have width : Prints input (fun _ => pair (tally k) []) :=
    (constant input (tally k)).both (constant input [])
  have dimensions : Prints input (fun a => cpTuple a.1 a.2.length k) :=
    prints_declared_count.both (prints_row_count.both width)
  have mark : Prints input (fun a => List.replicate a.1 false) := by
    apply (prints_declared_count.then_ (substitute (fun a : Nat × Rows => tally a.1) (fun _=>[false]))).congr
    intro a
    simp [← List.map_eq_flatMap,tally]
  have ragged : Computes input (fun a => rowRecords a.2) :=
    prints_declared_and_body.second.computes.then_ (computes_ragged_body.reindex Prod.snd)
  exact dimensions.computes.both (ragged.both mark.computes)

#print axioms computes_row
#print axioms computes_ragged_body
#print axioms computes_cp_bytes
end SharpUpper.Canonical
