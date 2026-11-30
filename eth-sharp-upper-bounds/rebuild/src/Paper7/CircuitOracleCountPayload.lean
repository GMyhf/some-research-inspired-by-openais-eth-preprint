import Paper7.CircuitOracleCountSeed
import Paper7.CircuitOracleCountReset
import Paper7.CircuitOracleCountDigits

/-! Emit the remaining clock and square-root padding, and physically
reset the shared arithmetic workspace. The caller's loop and input
length heads are preserved throughout the padding and reset. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def costPad (n k v : ℕ) := Padding.clockCost n k+Padding.growthCost v+
  ((2*(n+2+v+Padding.growthCost v)+1)*10+1)
def padding (k : ℕ) : Stmt Bool 10 := .seq (Padding.timed k) (.seq Padding.growthCode (CountReset.erase (List.finRange 10)))

theorem padded (n k v : ℕ) (out : Word) :
    ∃t≤costPad n k v, Does (padding k) (PowerCounter.frame (Padding.plain (n+2) v out) (n+2) 1 0) t
      (empty (out++List.replicate ((n+2)^k+2^(Fields.root 1 v)) false)) := by
  let before := out++List.replicate ((n+2)^k) false
  let start := Padding.plain (n+2) v before
  obtain ⟨t,fee,z,run,word⟩ := Padding.printed_growth (n+2) v before
  have cap (i : Fin 10) : z.reg i≤n+2+v+Padding.growthCost v := by
    have h := CountReset.growth run i
    have side : start.reg i≤n+2+v := by dsimp [start,Padding.plain];split <;> (try split) <;> omega
    change z.reg i≤start.reg i+t at h
    omega
  obtain ⟨u,uf,clear_⟩ := CountReset.cleared_bank z _ cap
  rw [word] at clear_
  have bytes : before++List.replicate (2^(Fields.root 1 v)) false=out++List.replicate ((n+2)^k+2^(Fields.root 1 v)) false := by
    simp [before,List.append_assoc]
  rw [bytes] at clear_
  refine ⟨_,?_,Does.seq (Padding.printed_clock n v k out) (Does.seq run clear_)⟩
  unfold costPad;omega

def close (m k : ℕ) := (seed m).seq (lift (padding k))
def closeFee (n j m k : ℕ) := seedCost n j m (Fields.width j)+costPad n k (payloadLen n m (Fields.width j))

theorem closed (n j m k : ℕ) (out : Word) :
    ∃t≤closeFee n j m k,Does (close m k) (bank n j 0 (temp j (Fields.width j) out)) t
      (bank n j 0 (empty (out++List.replicate ((n+2)^k+2^(Fields.root 1 (payloadLen n m (Fields.width j)))) false))) := by
  obtain ⟨u,bound,run⟩ := padded n k (payloadLen n m (Fields.width j)) out
  exact ⟨_,Nat.add_le_add_left bound _,Does.seq (seeded ..) (placed run ..)⟩

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.closed
