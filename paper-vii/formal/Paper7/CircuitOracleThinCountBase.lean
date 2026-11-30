import Paper7.CircuitOracleCountWriter
import Paper7.CircuitOracleCountDriver
import Paper7.CircuitOracleTaggedVerifier

/-! Print the true tagged count payload and the entire clock-length
zero suffix. The separate arbitrary width transducer will compute
and append precisely the remaining growth suffix for this payload. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def packet (z : Word) (T : ℕ) := true::(Tagged.pairWord z (List.replicate T false))
def slimPad (k : ℕ) : Stmt Bool 10 := (Padding.timed k).seq (CountReset.erase (List.finRange 10))
def tailFee (n k v : ℕ) := Padding.clockCost n k+((2*(n+2+v)+1)*10+1)
def close (m k : ℕ) := (CountBank.seed m).seq (lift (slimPad k))
def closeFee (n j m k : ℕ) := seedCost n j m (Fields.width j)+tailFee n k (payloadLen n m (Fields.width j))
def writer (m : Payload.Program) := ((Piece.arith (CountBank.header (label m))).thenDo (transfer some)).thenDo (.arith (close (label m).length m.2.2.2))
def fee (m : Payload.Program) (n j : ℕ) := let a:=(label m).length
  (leadFee a n j+DynamicHeader.price j a)+1+(2*n+1)+1+closeFee n j a m.2.2.2

theorem closed (n j m k : ℕ) (out : Word) : ∃u≤closeFee n j m k,
    Does (close m k) (bank n j 0 (temp j (Fields.width j) out)) u
      (bank n j 0 (empty (out++List.replicate ((n+2)^k) false))) := by
  let v:=payloadLen n m (Fields.width j)
  let S:=Padding.plain (n+2) v (out++List.replicate ((n+2)^k) false)
  have limit (i : Fin 10) : S.reg i≤n+2+v := by dsimp [S,Padding.plain];split <;> (try split) <;> omega
  obtain ⟨u,ub,clear⟩:=CountReset.cleared_bank S _ limit
  have path:=Does.seq (seeded n j m (Fields.width j) out) (placed (Does.seq (Padding.printed_clock n v k out) clear) n j 0)
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left ub _) _,path⟩

theorem printed (m : Payload.Program) (x : ReductionLanguages.Input) (j : ℕ) (A : Word→Bool) :
    let f:=packet (request m (sourceWord x) j) (Payload.clock m x.1)
    Runs (writer m) x A (start x.1 j) {(start x.1 j) with word:=f} (fee m x.1 j) := by
  let n:=x.1
  let l:=label m
  let s:=temp j (Fields.width j) (beforeInput l n j)
  have len : (sourceWord x).length=n := List.length_ofFn ..
  obtain ⟨h,hb,header_⟩:=header_done l n j
  have H:=run_more (run_arith x A (0:ℤ) header_) hb
  have body:=copy_run x A (bank n j 0 s).reg (beforeInput l n j) (show (bank n j 0 s).reg 12=0 from rfl) some
  rw [List.filterMap_some] at body
  obtain ⟨v,vb,last⟩:=closed n j l.length m.2.2.2 (beforeInput l n j++sourceWord x)
  have tail:=run_more (run_arith x A (0:ℤ) last) vb
  have path:=run_join (run_join H body) tail
  have bytes : (beforeInput l n j++sourceWord x)++List.replicate ((n+2)^m.2.2.2) false=
      packet (request m (sourceWord x) j) (Payload.clock m x.1) := by
    rw [←len,header_value,len];simp [packet,Tagged.pairWord,Relativized.header,List.append_assoc,Payload.clock,n]
  exact bytes ▸ path

theorem local_writer (m : Payload.Program) : Streams.Local (writer m).code :=
  Streams.local_link (Streams.local_link (Streams.local_arith _) (Streams.local_link (CountDriver.scan_local _ _) (CountDriver.rewind_local _))) (Streams.local_arith _)

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.printed
