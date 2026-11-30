import ClauseRankBank
import ClauseForwardSemantics

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeSupportNormalize (records)
open SharpETH.Compact.NativeIncidenceEnvelope (Query rowFrames)

def DigitClause.supports {k} (s : DigitClause k) : List (Finset (Fin s.n)) :=
  if s.d.bit then s.job.clause.base.stateTerms else []

theorem digit_result_records {k} (s : DigitClause k) :
    s.result = records s.supports := by
  cases h:s.d.bit <;> simp [h,DigitClause.result,DigitClause.supports,
    FixedClause.result,records,SharpUpper.Canonical.serial]

def BankContext.rowTerms {k} (s : BankContext k) (ds : List s.Digit) : List (Finset (Fin s.n)) :=
  ds.flatMap fun d=>(s.job d).supports

private theorem records_flat_generic {n : Nat} {α : Type}
    (f : α → List (Finset (Fin n))) (L : List α) :
    records (L.flatMap f) = L.flatMap (fun S => records (f S)) := by
  have append_records (U V : List (Finset (Fin n))) :
      records (U ++ V) = records U ++ records V := by
    induction U with
    | nil => simp [records, SharpUpper.Canonical.serial]
    | cons x xs ih =>
      simp only [List.cons_append, SharpETH.Compact.NativeSupportNormalize.records_cons, ih]
      simp [← SharpETH.Compact.NativeSupportNormalize.pair_cat, List.append_assoc]
  induction L with
  | nil => simp [records, SharpUpper.Canonical.serial]
  | cons x xs ih => simp only [List.flatMap_cons, append_records, ih]

theorem exact_bank_row {k} (s : BankContext k) (ds : List s.Digit) :
    ds.flatMap s.termWord = records (s.rowTerms ds) := by
  rw [BankContext.rowTerms,records_flat_generic]
  apply congrArg (List.flatMap · ds)
  funext d
  exact digit_result_records _

def BankContext.plainQuery {k} (s : BankContext k) (history : List (List s.Digit)) : Query :=
  ⟨s.n,history.map s.rowTerms⟩

theorem exact_bank_query {k} (s : BankContext k) (history : List (List s.Digit)) :
    pair (tally s.n) (history.flatMap s.frameRow) = (s.plainQuery history).input := by
  change pair (tally s.n) (history.flatMap s.frameRow) =
    pair (tally s.n) (rowFrames (history.map s.rowTerms))
  apply congrArg (pair (tally s.n))
  induction history with
  | nil => rfl
  | cons r rs ih =>
    change s.frameRow r ++ rs.flatMap s.frameRow =
      SharpUpper.Canonical.pair (records (s.rowTerms r)) [] ++ rowFrames (rs.map s.rowTerms)
    rw [ih,BankContext.frameRow,exact_bank_row]
    rfl

theorem actual_plain_kernel_query (k : Nat) :
    Computes (fun p : Σ s : BankContext k, List (List s.Digit)=>pair p.1.word (serialInput p.1.rankWord p.2))
      (fun p=>(p.1.plainQuery p.2).input) := by
  have w := copy (fun p : Σ s : BankContext k, List (List s.Digit)=>pair p.1.word (serialInput p.1.rankWord p.2))
  -- Header comes from the actual retained table context, not semantic n.
  have header : Prints (fun p : Σ s : BankContext k, List (List s.Digit)=>pair p.1.word (serialInput p.1.rankWord p.2))
      (fun p=>tally p.1.n) := w.first.second.first
  apply (header.computes.both (actual_rank_history_bank k)).congr
  intro p
  exact exact_bank_query p.1 p.2

#print axioms exact_bank_query
#print axioms actual_plain_kernel_query
end SharpETH.GeneralSender.ClauseBank
