import ClauseRankQuery

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical (cpInput cpTuple)

structure FramedHistory (k : Nat) where
  table : BankContext k
  frames : List (List table.Digit)

def FramedHistory.rawRows {k} (s : FramedHistory k) : List (List Nat) :=
  s.table.clauses.map (List.map Subtype.val)
def FramedHistory.parsed {k} (s : FramedHistory k) :=
  cpInput s.table.n k s.rawRows
def FramedHistory.rawDigits {k} (s : FramedHistory k) :=
  serialInput s.table.rankWord s.frames
def FramedHistory.source {k} (s : FramedHistory k) :=
  pair (tally (s.table.w+1)) (pair s.parsed s.rawDigits)
def FramedHistory.job {k} (s : FramedHistory k) : Σ a : BankContext k, List (List a.Digit) :=
  ⟨s.table,s.frames⟩

theorem real_ingress_fields (k : Nat) :
    Prints (FramedHistory.source (k:=k)) (fun s=>pair s.table.word s.rawDigits) := by
  let raw := copy (FramedHistory.source (k:=k))
  have parserOutput : Prints (FramedHistory.source (k:=k))
      (fun s=> pair (cpTuple s.table.n s.rawRows.length k)
        (pair s.table.table (List.replicate s.table.n false))) := raw.second.first
  exact (raw.first.both (parserOutput.first.first.both parserOutput.second.first)).both raw.second.second

theorem actual_canonical_history_query (k : Nat) :
    Computes (FramedHistory.source (k:=k)) (fun s=>(s.table.plainQuery s.frames).input) := by
  have run := (actual_plain_kernel_query k).reindex FramedHistory.job
  exact (real_ingress_fields k).computes.then_ run

#print axioms real_ingress_fields
#print axioms actual_canonical_history_query
end SharpETH.GeneralSender.ClauseBank
