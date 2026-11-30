import ClauseOuterPorts

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)

structure FinalJob (k : Nat) where
  req : MeasuredHistory k
  firstRank : Nat
  tail : List Nat
  zero : req.candidate = 0
  order : req.accepted = firstRank::tail

theorem actual_final_sender (k : Nat) (basis : FinalJob k → Word)
    (basisParameter : Prints basis (fun s=>tally s.req.B)) :
    Computes (fun s=>retainedBody s.req.rawCNF (basis s) s.req.acceptedWord)
      (fun s=>s.req.scoreQuery) := by
  let src := fun s : FinalJob k=>retainedBody s.req.rawCNF (basis s) s.req.acceptedWord
  have r := copy src
  have rest : Prints src (fun s=>pair (mask (s.req.table.w+1) s.firstRank)
      (SharpUpper.Canonical.serial (s.tail.map (mask (s.req.table.w+1))))) := by
    apply r.second.second.congr
    intro s
    unfold MeasuredHistory.acceptedWord
    rw [s.order,List.map_cons, SharpETH.GeneralSender.Radix.History.serial_cons]
  have zero_ : Prints src (fun s=>s.req.candidateWord) := by
    apply (rest.first.then_ (substitute (fun s : FinalJob k=>mask (s.req.table.w+1) s.firstRank)
      (fun _=>[false]))).congr
    intro s
    unfold MeasuredHistory.candidateWord
    rw [s.zero, ← List.map_eq_flatMap,List.map_const',size]
    simp [mask,Paper7.NativeBinary.low_digits,List.replicate_succ]
  have prep : Prints src (fun s=>s.req.parameterInput) :=
    (r.second.first.then_ basisParameter).both (r.first.both (zero_.both r.second.second))
  exact prep.computes.then_ ((all_actual_history_query k).reindex FinalJob.req)

open SharpETH.Compact.NativeIncidenceEnvelope (Query rowFrames)

def FinalJob.exactQuery {k} (s : FinalJob k) : Query :=
  s.req.table.plainQuery
    (s.req.accepted.map fun r=>s.req.table.radixWord s.req.packet.slots r s.req.cap)

theorem strip_internal_candidate (k : Nat) :
    Prints (fun s : FinalJob k=>s.req.scoreQuery) (fun s=>s.exactQuery.input) := by
  have raw : Prints (fun s : FinalJob k=>s.req.scoreQuery)
    (fun s=>pair (tally s.req.table.n)
      (pair (SharpETH.Compact.NativeSupportNormalize.records
        (s.req.table.rowTerms (s.req.table.radixWord s.req.packet.slots s.req.candidate s.req.cap)))
        (rowFrames (s.req.accepted.map fun r=>s.req.table.rowTerms
          (s.req.table.radixWord s.req.packet.slots r s.req.cap))))) := by
    apply (copy (fun s : FinalJob k=>s.req.scoreQuery)).congr
    intro s
    unfold MeasuredHistory.scoreQuery Query.input BankContext.plainQuery NativeRankPacket.history
    simp only [List.map_cons,List.map_map,Function.comp_def]
    unfold rowFrames SharpUpper.Canonical.serial
    simp [SharpETH.Compact.NativeSupportNormalize.pair_cat,MeasuredHistory.packet]
  apply (raw.first.both raw.second.second).congr
  intro s
  simp [FinalJob.exactQuery, BankContext.plainQuery, Query.input, List.map_map, Function.comp_def]

theorem actual_final_exact_sender (k : Nat) (basis : FinalJob k → Word)
    (basisParameter : Prints basis (fun s=>tally s.req.B)) :
    Computes (fun s=>retainedBody s.req.rawCNF (basis s) s.req.acceptedWord)
      (fun s=>s.exactQuery.input) :=
  (actual_final_sender k basis basisParameter).then_ (strip_internal_candidate k).computes

#print axioms actual_final_sender
#print axioms strip_internal_candidate
#print axioms actual_final_exact_sender
end SharpETH.GeneralSender.ClauseBank
