import Paper7.CircuitOracleThinCountAddress
import Paper7.CircuitOracleThinCountRecords
import Paper7.CircuitOracleThinCountQueries

/-! The fixed ordinary mapper completes all dynamic count packets.
Every actual intermediate word has a length determined by n and j
alone. The canonical derived address remains the original clocked
machine's address, evaluated in the same final oracle. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open Preparation WordSimulation.MultiTape ReductionLanguages CountBank

def sourceSize (m : Payload.Program) (n j : ℕ) :=
  n+(2*Fields.width (Encodable.encode m)+2)+(2*Fields.width j+1)
def packetSize (m : Payload.Program) (n j : ℕ) := 2*sourceSize m n j+2+Payload.clock m n
def answered (w : ℕ→ℕ) (m : Payload.Program) (x : Input) (j : ℕ) :=
  CountDigits.address (Stage.Thin.growth w) m (sourceWord x) j
def addressSize (w : ℕ→ℕ) (m : Payload.Program) (n j : ℕ) :=
  packetSize m n j+2^(4*ThinInput.value w 0 (sourceSize m n j))
def localTime (H : WidthMachine.Computes w) (m : Payload.Program) (n j : ℕ) :=
  oneTime H (sourceSize m n j) (packetSize m n j)
def digits (m : Payload.Program) (n : ℕ) := indices (Payload.clock m n) (Payload.clock m n+1)

theorem sizes (m : Payload.Program) (x : Input) (j : ℕ) :
    (request m (sourceWord x) j).length=sourceSize m x.1 j ∧ (item m x j).length=packetSize m x.1 j := by
  have h : (request m (sourceWord x) j).length=sourceSize m x.1 j := by
    rw [request,Payload.count_size];simp only [sourceWord,List.length_ofFn,sourceSize]
  exact ⟨h,by simp [item,packet,Tagged.pairWord,Fields.unary,packetSize,h];omega⟩

theorem address_word (w : ℕ→ℕ) (m : Payload.Program) (x : Input) (j : ℕ) :
    let z:=request m (sourceWord x) j
    item m x j++List.replicate (2^(4*ThinInput.value w 0 z.length)) false=answered w m x j := by
  let z:=request m (sourceWord x) j
  have cpu : Payload.work z=Payload.clock m x.1 := by
    change Payload.work (Payload.request m (some j) (sourceWord x)).word=_
    rw [Payload.work,Payload.loaded]
    simp only [Payload.request,sourceWord,List.length_ofFn]
  change packet z (Payload.clock m x.1)++List.replicate _ false=derived (Payload.pad (Stage.Thin.growth w)) z
  rw [derived,Payload.pad,cpu,show 2*z.length+2+Payload.clock m x.1+Stage.Thin.growth w z.length-(2*z.length+2)=
    Payload.clock m x.1+Stage.Thin.growth w z.length by omega,List.replicate_add]
  simp only [packet,Tagged.pairWord,Relativized.header,List.cons_append,List.append_assoc]
  rfl

theorem address_length (w : ℕ→ℕ) (m : Payload.Program) (x : Input) (j : ℕ) :
    (answered w m x j).length=addressSize w m x.1 j := by
  have eq:=address_word w m x j;dsimp only at eq
  rw [←eq,List.length_append,List.length_replicate,(sizes m x j).1,(sizes m x j).2]
  rfl

theorem maps (H : WidthMachine.Computes w) (m : Payload.Program) (x : Input) (j : ℕ) :
    Scratch.Map.Valid (device H) (filePort H) (item m x) (answered w m x) (localTime H m x.1) j := by
  let z:=request m (sourceWord x) j
  let tail:=List.replicate (Payload.clock m x.1) false
  have Q:=full_address H z tail
  change ∃t≤oneTime H z.length (item m x j).length,let C:=run (device H).machine ((device H).initial (Fields.word (item m x j))) t
    (device H).stopped C ∧ C.head (filePort H)=0 ∧ ∀a b,C.tape (filePort H) a b=
      RawWriter.sourceCell (Fields.word (item m x j++List.replicate (2^(4*ThinInput.value w 0 z.length)) false)) a b at Q
  have eq:=address_word w m x j;dsimp only at eq
  rw [show item m x j++List.replicate (2^(4*ThinInput.value w 0 z.length)) false=answered w m x j from eq,
    show z.length=sourceSize m x.1 j from (sizes m x j).1,(sizes m x j).2] at Q
  exact Q

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.maps
