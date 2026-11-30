import ClauseOriginalRankJoin
import ClauseScheduleTally
import Paper7.NativePublicBinaryFiles
import CanonicalDimensionsPrints

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.GeneralSender.Radix
open ETHSharpOuter.BinaryCodeParams (distanceDenom)
open SharpUpper.Canonical (source serial)

structure MeasuredHistory (k : Nat) where
  table : BankContext k
  B : Nat
  candidate : Nat
  accepted : List Nat
  cap : 2*table.clauses.length≤2^(table.w+1)
  fit : ∀ r ∈ candidate::accepted, r<2^(table.w+1)

def MeasuredHistory.packet {k} (s : MeasuredHistory k) : NativeRankPacket k :=
  ⟨s.table,distanceDenom s.table.clauses.length s.B,s.candidate,s.accepted,s.cap,s.fit⟩

def MeasuredHistory.rawCNF {k} (s : MeasuredHistory k) :=
  source s.table.n (s.table.clauses.map (List.map Subtype.val))
def MeasuredHistory.src {k} (s : MeasuredHistory k) :=
  pair (tally (s.table.w+1)) (pair (tally s.B)
    (pair s.rawCNF (pair (mask (s.table.w+1) s.candidate) (serial (s.accepted.map (mask (s.table.w+1)))))))

private theorem actual_count {k : Nat} :
    Prints (MeasuredHistory.rawCNF (k:=k))
      (fun s => tally s.table.clauses.length) := by
  let view : MeasuredHistory k → Nat × List (List Nat) := fun s=> (s.table.n,s.table.clauses.map (List.map Subtype.val))
  apply (SharpUpper.Canonical.Physical.CPCursor.prints_row_count.reindex view).congr
  intro s
  change SharpUpper.Canonical.tally ((s.table.clauses.map (List.map Subtype.val)).length) = _
  rw [List.length_map]
  rfl

theorem actual_measured_history_query (k : Nat) :
    Computes (MeasuredHistory.src (k:=k))
      (fun s=>(s.table.plainQuery s.packet.history.frames).input) := by
  let src := MeasuredHistory.src (k:=k)
  have raw := copy src
  have bw : Prints src (fun s=>tally (s.table.w+1)) := raw.first
  have b : Prints src (fun s=>tally s.B) := raw.second.first
  have cnf : Prints src (MeasuredHistory.rawCNF (k:=k)) := raw.second.second.first
  have m : Prints src (fun s=>tally s.table.clauses.length) := cnf.then_ actual_count
  have p := actual_distance_tally src (fun s=>s.table.clauses.length) MeasuredHistory.B
    (fun s=>s.table.inhabitedBank) m b
  have dTally : Prints src (fun s=>tally (2*s.table.clauses.length)) := by
    apply (m.append m).congr
    intro s
    simp [tally,Nat.two_mul]
  have dWidth : Prints src (fun s=>tally ((s.table.w+1)+1)) := bw.successor
  have dFits (s : MeasuredHistory k) : 2*s.table.clauses.length<2^((s.table.w+1)+1) := by
    rw [pow_succ]
    have h := s.cap
    have q := Nat.two_pow_pos (s.table.w+1)
    omega
  have dBig := Paper7.NativePublicNumbers.binary_from src (fun s=>(s.table.w+1)+1)
    (fun s=>2*s.table.clauses.length) dFits dWidth dTally
  have dLittle := dBig.computes.then_ (actual_reverse.reindex
    (fun s : MeasuredHistory k=>Paper7.CircuitEncoding.Code.field ((s.table.w+1)+1)
      (2*s.table.clauses.length)))
  have divisor : Computes src
      (fun s=>encode ((s.table.w+1)+1) s.packet.batch.candidate.d) := by
    apply dLittle.congr
    intro s
    let width := (s.table.w+1)+1
    let value := 2*s.table.clauses.length
    change (Paper7.CircuitEncoding.Code.field width value).reverse = encode width (value:Nat)
    have eq : Paper7.CircuitEncoding.Code.field width value=(mask width value).reverse := by
      unfold Paper7.CircuitEncoding.Code.field mask
      rw [low_digits,Paper7.NativePublicBinary.reverse_ofFn]
      apply congrArg List.ofFn
      funext j
      have e : j.rev.val=width-1-j.val := by
        change width-(j.val+1)=_; omega
      rw [e]
      exact Paper7.UniversalGenerator.digits_bit _ _ (dFits s) j
    rw [eq,List.reverse_reverse]
    exact (encode_cast _ _).symm
  have init : Computes src (fun s=>s.packet.source) :=
    (bw.computes.both (divisor.both p.computes)).both
      (raw.second.second.second.first.computes.both (cnf.computes.both raw.second.second.second.second.computes))
  exact init.then_ ((actual_binary_history_kernel_query k).reindex (MeasuredHistory.packet (k:=k)))

def MeasuredHistory.parameterInput {k} (s : MeasuredHistory k) :=
  pair (tally s.B) (pair s.rawCNF
    (pair (mask (s.table.w+1) s.candidate) (serial (s.accepted.map (mask (s.table.w+1))))))

theorem all_actual_history_query (k : Nat) :
    Computes (MeasuredHistory.parameterInput (k:=k))
      (fun s=>(s.table.plainQuery s.packet.history.frames).input) := by
  let src := MeasuredHistory.parameterInput (k:=k)
  have raw := copy src
  have w : Prints src (fun s=>tally (s.table.w+1)) := by
    apply (raw.second.second.first.then_ (substitute
      (fun s : MeasuredHistory k=>mask (s.table.w+1) s.candidate) (fun _=>[true]))).congr
    intro s
    change (mask (s.table.w+1) s.candidate).flatMap (fun _=>[true])=List.replicate (s.table.w+1) true
    rw [← List.map_eq_flatMap,List.map_const',NativeDfsLeaf.MaskFile.size]
  have ready : Prints src (MeasuredHistory.src (k:=k)) := w.both raw
  exact ready.computes.then_ (actual_measured_history_query k)

#print axioms all_actual_history_query
#print axioms actual_measured_history_query
end SharpETH.GeneralSender.ClauseBank
