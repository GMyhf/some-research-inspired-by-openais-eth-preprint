import RawRaggedGeometry
import Paper7.NativePublicNumberFiles

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7 Paper7.NativeDfsControl.Files
open SharpETH.Fixed.Producer
open SharpUpper.Canonical (cpTuple row)
open Paper7.NativeDfsNetwork.Directory.Creation (originWidth)

theorem ragged_N :
    Computes LegalClauseBank.source (fun a=>tally a.n) := by
  let p : LegalClauseBank → ClauseAddress := fun a=>(a.address ⟨0,a.mpos⟩).a.p
  have launch : Prints LegalClauseBank.source (fun a=>(p a).source) :=
    (copy LegalClauseBank.source).both (constant LegalClauseBank.source [])
  exact launch.computes.then_ (one_external_row.reindex p)

theorem ragged_L :
    Computes LegalClauseBank.source (fun a=>tally a.geometry.L) :=
  (physical_all_rows.then_ (count_framed_records.reindex
    (fun a : LegalClauseBank=>a.allRows.map serial))).congr
    (fun a=>by rw [Function.comp_apply,List.length_map];rfl)

theorem ragged_R :
    Computes LegalClauseBank.source (fun a=>tally a.geometry.R) := by
  have keys := physical_packed_stream.then_ (dictionary_from_packed.reindex LegalClauseBank.packedRecords)
  exact keys.then_ (count_framed_records.reindex (fun a : LegalClauseBank=>a.packedRecords.keys.dedup))

theorem ragged_E :
    Computes LegalClauseBank.source (fun a=>tally a.geometry.data.records.length) :=
  (physical_packed_stream.then_ (count_framed_records.reindex (fun a : LegalClauseBank=>
    a.packedRecords.records.map OccurrenceRecords.pack))).congr
    (fun a=>by rw [Function.comp_apply,List.length_map];rfl)

theorem addTally {I : Type} {s : I→Word} {x y : I→Nat}
    (a : Computes s (fun i=>tally (x i))) (b : Computes s (fun i=>tally (y i))) :
    Computes s (fun i=>tally (x i+y i)) :=
  (a.append b).congr (fun i=>by rw [tally,tally,tally,List.replicate_add])

theorem mulTally {I : Type} {s : I→Word} {x : I→Nat}
    (a : Computes s (fun i=>tally (x i))) (c : Nat) :
    Computes s (fun i=>tally (c*x i)) := by
  induction c with
  | zero => simpa only [Nat.zero_mul] using (constant s (tally 0)).computes
  | succ c ih => simpa only [Nat.succ_mul] using addTally ih a

def raggedVertices (a : LegalClauseBank) : Nat :=
    (a.geometry.L+a.n)+(a.geometry.R+a.n)

def raggedWidth (a : LegalClauseBank) : Nat :=
    originWidth (raggedVertices a) (a.geometry.data.records.length+a.n)

theorem ragged_vertex_count :
    Computes LegalClauseBank.source (fun a=>tally (raggedVertices a)) :=
  addTally (addTally ragged_L ragged_N) (addTally ragged_R ragged_N)

theorem ragged_width :
    Computes LegalClauseBank.source (fun a=>tally (raggedWidth a)) := by
  exact addTally (addTally (mulTally ragged_vertex_count 7)
    (mulTally (addTally ragged_E ragged_N) 24)) (constant LegalClauseBank.source (tally 1)).computes

#print axioms ragged_N
#print axioms ragged_vertex_count
#print axioms ragged_width
end
end SharpETH.Fixed.PreparedBank

