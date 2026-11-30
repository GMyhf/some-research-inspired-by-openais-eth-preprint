import Paper7.CircuitOracleCountDriver
import Paper7.ReductionPolynomialSize

/-! Bound all real query preparation, padding, response, erasure and
preparation for the next digit by a fixed polynomial in a common
numeric envelope. The number of rows and square-root padding lengths
are bounded separately on the original input scale. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountFee
open CountDriver ReductionLanguages

def clockBound (k N : ℕ) := (k+1)*(10*(N+2)+6)*(N+2)^k
def growthBound (N : ℕ) := (14*N+8)*N+1+1+((10*N+5)*N+2+3*N)
def padBound (k N : ℕ) := clockBound k N+(3*(N+2)^k+1)+growthBound N+((2*(N+2+N+growthBound N)+1)*10+1)
def headerBound (N : ℕ) := DynamicHeader.measureFee N+((10*N+3)+((N+3)+(3*N+1))+BinaryCounter.fee N)
def row (k N : ℕ) := (CountBank.leadFee N N N+headerBound N)+1+(2*N+1)+1+
  (CountBank.seedCost N N N N+padBound k N)+((2*N+2+(N+2)^k+N)+2)
def initial (k N : ℕ) := 2*N+1+1+((7*N+2+(3+1))+(clockBound k N+((3*(N+2)^k+1)+(2*(N+2)+1))))+2
def total (k N : ℕ) := initial k N+((N+2)^k+1)*(row k N+1)

theorem address_size (m : Pr) (x : Input) (j : ℕ) :
    let v := CountBank.payloadLen x.1 (CountBank.label m).length (Fields.width j)
    (CountDriver.address m x j).length=2*v+2+(x.1+2)^m.2.2.2+2^(Fields.root 1 v) := by
  let z := (Payload.request m (some j) (sourceWord x)).word
  have length := CountBank.label_size m (sourceWord x) j
  change z.length=_ at length
  have len : (sourceWord x).length=x.1 := by simp [sourceWord]
  rw [len] at length
  have cost : Payload.work z=(x.1+2)^m.2.2.2 := by
    change Payload.work (Payload.request m (some j) (sourceWord x)).word=_
    rw [Payload.work,Payload.loaded]
    simp [Payload.request,Payload.clock,sourceWord]
  change (derived (Payload.pad SquareMachine.growth) z).length=_
  rw [derived_size _ _ (by unfold Payload.pad;omega),Payload.pad,cost,SquareMachine.growth,length]

theorem issue (m : Pr) (x : Input) (j N : ℕ) (ni : x.1≤N) (ji : j≤N) (li : (CountBank.label m).length≤N)
    (vi : CountBank.payloadLen x.1 (CountBank.label m).length (Fields.width j)≤N)
    (gi : 2^(Fields.root 1 (CountBank.payloadLen x.1 (CountBank.label m).length (Fields.width j)))≤N) :
    CountDriver.issue m x j≤row m.2.2.2 N := by
  let n := x.1
  let k := m.2.2.2
  let l := (CountBank.label m).length
  let B := Fields.width j
  let v := CountBank.payloadLen n l B
  have b : B≤N := by change n+B+B+(l+1)≤N at vi;omega
  have root : Fields.root 1 v≤N := (Nat.lt_two_pow_self (n:=Fields.root 1 v)).le.trans gi
  have grow : Padding.growthCost v≤growthBound N := by dsimp only [Padding.growthCost,growthBound];gcongr
  have clk : PowerCounter.clock (n+2) k≤clockBound k N := by
    apply (PowerCounter.clock_bound (n+2) k (Nat.succ_pos _)).trans
    unfold clockBound;gcongr
  have outer : CountBank.costPad n k v≤padBound k N := by unfold CountBank.costPad Padding.clockCost padBound;gcongr
  have small : BinaryCounter.fee j≤BinaryCounter.fee N := by unfold BinaryCounter.fee BinaryCounter.digitFee;gcongr
  have heading : DynamicHeader.price j l≤headerBound N := by
    dsimp only [DynamicHeader.price,headerBound,DynamicHeader.measureFee];gcongr
  have seed : CountBank.seedCost n j l B≤CountBank.seedCost N N N N := by unfold CountBank.seedCost;gcongr
  have lead : CountBank.leadFee l n j≤CountBank.leadFee N N N := by unfold CountBank.leadFee;gcongr
  have bytes : (CountDriver.address m x j).length≤2*N+2+(N+2)^k+N := by rw [address_size];gcongr
  dsimp only [CountDriver.issue,CountBank.time,CountBank.closeFee,row]
  gcongr

theorem polynomial (k : ℕ) : PolyBound (total k) := by
  unfold total initial row headerBound padBound growthBound clockBound DynamicHeader.measureFee BinaryCounter.fee
    BinaryCounter.digitFee CountBank.leadFee CountBank.seedCost
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

end Paper7.CircuitLanguages.Relativized.Counter.CountFee
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountFee.issue
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountFee.polynomial
