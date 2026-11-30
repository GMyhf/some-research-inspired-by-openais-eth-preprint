import ExternalClauseKeys
import FramedRecordMap
import PackedOccurrenceOrdinals

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open scoped Classical

noncomputable def ExternalClause.hasVar (a : ExternalClause) (j : Nat) : Bool :=
  decide (∃ c∈a.p.rows.get a.p.c,c/2=j)

def ExternalClause.keys (a : ExternalClause) : List Word :=
  ((List.range a.p.n).filter a.hasVar).map (externalKey a.p.c.val)

theorem key_encoding_exact (a : ExternalClause) :
    NativeDfsBatch.collected a.keyChunk a.p.n = serial a.keys := by
  unfold NativeDfsBatch.collected ExternalClause.keys serial SharpUpper.Canonical.serial
  generalize List.range a.p.n = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    classical
    by_cases h : ∃ c∈a.p.rows.get a.p.c,c/2=j
    · have eq : a.hasVar j=true := decide_eq_true h
      have k : a.keyChunk j = pair (externalKey a.p.c.val j) [] := if_pos h
      rw [List.flatMap_cons,k,ih,List.filter_cons,if_pos eq,List.map_cons,List.flatMap_cons]
      rfl
    · have eq : a.hasVar j=false := decide_eq_false h
      have k : a.keyChunk j = [] := if_neg h
      simp only [List.flatMap_cons,k,ih,List.filter_cons,eq,Bool.false_eq_true,if_false,List.nil_append]

theorem encoded_external_keys :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>serial a.keys) :=
  external_keys_from_ragged_clause.congr key_encoding_exact

structure LegalExternalClause where
  a : ExternalClause
  valid : ∀ c∈a.p.rows.get a.p.c, c/2<a.p.n

theorem external_keys_nonempty (q : LegalExternalClause) : 0<q.a.keys.length := by
  let row := q.a.p.rows.get q.a.p.c
  let c := row.get ⟨0,q.a.nonempty⟩
  have hm : c∈row := List.get_mem ..
  have lt : c/2<q.a.p.n := q.valid c hm
  have hmem : externalKey q.a.p.c.val (c/2) ∈ q.a.keys := by
    apply List.mem_map.mpr
    refine ⟨c/2,List.mem_filter.mpr ⟨List.mem_range.mpr lt,?_⟩,rfl⟩
    exact decide_eq_true ⟨c,hm,rfl⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨j,h,_⟩
  exact (Nat.zero_le j).trans_lt h

/-- Real clause occurrences attach the actual owner by copying the addressed
clause ordinal as a unary record, rather than relying on implicit row order. -/
theorem physical_external_occurrences :
    Computes (fun q : LegalExternalClause=>q.a.p.source)
      (fun q=>serial (q.a.keys.map (fun w=>OccurrenceRecords.pack (q.a.p.c.val,w)))) := by
  let src : LegalExternalClause → Word := fun q=>q.a.p.source
  let ctx : LegalExternalClause → Word := fun q=>tally q.a.p.c.val
  let ws : LegalExternalClause → List Word := fun q=>q.a.keys
  have c : Computes src ctx := (copy src).second.computes
  have b := encoded_external_keys.reindex LegalExternalClause.a
  exact (c.both b).then_
    (map_framed_nonempty ctx ws external_keys_nonempty _
      (copy _).computes)

#print axioms key_encoding_exact
#print axioms physical_external_occurrences
end
end SharpETH.Fixed.Producer
