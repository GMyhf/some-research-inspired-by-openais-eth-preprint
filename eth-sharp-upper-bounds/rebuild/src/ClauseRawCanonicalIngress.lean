import ClauseCanonicalIngress
import CanonicalBodyComputes

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical (source computes_cp_bytes)

def FramedHistory.rawSource {k} (s : FramedHistory k) :=
  pair (tally (s.table.w+1)) (pair (SharpUpper.Canonical.source s.table.n s.rawRows) s.rawDigits)

theorem proper_raw_canonical_history_query (k : Nat) :
    Computes (FramedHistory.rawSource (k:=k)) (fun s=>(s.table.plainQuery s.frames).input) := by
  let src := FramedHistory.rawSource (k:=k)
  let p : FramedHistory k → Nat × List (List Nat) := fun s=> (s.table.n,s.rawRows)
  have base := copy src
  have raw : Prints src (fun s=>source (p s).1 (p s).2) := base.second.first
  have parse : Computes src (FramedHistory.parsed (k:=k)) :=
    raw.computes.then_ ((computes_cp_bytes k).reindex p)
  have launch : Computes src (FramedHistory.source (k:=k)) :=
    base.first.computes.both (parse.both base.second.second.computes)
  exact launch.then_ (actual_canonical_history_query k)

#print axioms proper_raw_canonical_history_query
end SharpETH.GeneralSender.ClauseBank
