import ClauseRawCanonicalIngress
import ClauseRadixBinding
import OuterRadixWord
import RankHistory

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.GeneralSender.Radix
open SharpETH.GeneralSender.Radix.History
open SharpUpper.Canonical (serial)

structure NativeRankPacket (k : Nat) where
  table : BankContext k
  slots : Nat
  candidate : Nat
  accepted : List Nat
  radixCap : 2*table.clauses.length≤2^(table.w+1)
  rankCapacity : ∀ r ∈ candidate::accepted, r<2^(table.w+1)

def NativeRankPacket.request {k} (s : NativeRankPacket k) (rank : Nat) : Request :=
  outerRequest (s.table.w+1) s.table.clauses.length s.slots rank s.table.inhabitedBank s.radixCap

def NativeRankPacket.batch {k} (s : NativeRankPacket k) : Batch :=
  ⟨(s.request s.candidate).digit,s.slots,s.accepted.map (mask (s.table.w+1))⟩

def NativeRankPacket.history {k} (s : NativeRankPacket k) : FramedHistory k :=
  ⟨s.table,(s.candidate::s.accepted).map (fun r=>s.table.radixWord s.slots r s.radixCap)⟩

def NativeRankPacket.source {k} (s : NativeRankPacket k) :=
  pair s.batch.boot.meta
    (pair (s.batch.candidate.current)
      (pair (SharpUpper.Canonical.source s.table.n s.history.rawRows) (serial s.batch.accepted)))

theorem exact_actual_rank_history {k} (s : NativeRankPacket k) :
    s.batch.out=s.history.rawDigits := by
  change serial ((s.batch.candidate.current::s.batch.accepted).map
    (fun w=>(s.batch.boot.req w).out)) =
    serialInput s.table.rankWord ((s.candidate::s.accepted).map
      (fun r=>s.table.radixWord s.slots r s.radixCap))
  rw [exact_history_wire_numeric]
  change serial (((s.candidate::s.accepted).map (mask (s.table.w+1))).map
    (fun w=>(s.batch.boot.req w).out)) = _
  rw [List.map_map]
  apply congrArg serial
  apply List.map_congr_left
  intro r hr
  have h := outer_request_output (s.table.w+1) s.table.clauses.length s.slots r
    s.table.inhabitedBank s.radixCap (s.rankCapacity r hr)
  exact h

theorem actual_binary_history_kernel_query (k : Nat) :
    Computes (NativeRankPacket.source (k:=k)) (fun s=>(s.table.plainQuery s.history.frames).input) := by
  let src := NativeRankPacket.source (k:=k)
  let raw := copy src
  have batchInput : Prints src (fun s=>s.batch.src) :=
    raw.first.both (raw.second.first.both raw.second.second.second)
  have digits : Computes src (fun s=>s.history.rawDigits) := by
    have run := batchInput.computes.then_ (History.actual_batch.reindex (NativeRankPacket.batch (k:=k)))
    exact run.congr exact_actual_rank_history
  have launch : Computes src (fun s=>s.history.rawSource) :=
    raw.first.first.computes.both (raw.second.second.first.computes.both digits)
  exact launch.then_ ((proper_raw_canonical_history_query k).reindex NativeRankPacket.history)

#print axioms exact_actual_rank_history
#print axioms actual_binary_history_kernel_query
end SharpETH.GeneralSender.ClauseBank
