import Paper7.CircuitOracleDerived
import Paper7.CircuitOracleCountIndexField
import Paper7.CircuitSparseQuerySize

/-! Enumerate every bit of the true branching count using one fixed
oracle. The addresses use the original machine, original input, and
the changing index. Prematurely accepting leaves retain their original
single contribution. -/
namespace Paper7.CircuitLanguages.Relativized.CountDigits
open Counter ReductionCalls

def address (growth : ℕ→ℕ) (m : Payload.Program) (x : Word) (j : ℕ) :=
  derived (Payload.pad growth) (Payload.request m (some j) x).word

def pass (g : ℕ→Word) : ℕ→Word→Plan Unit Word Bool Word
  | 0,out=>.done () out.reverse
  | j+1,out=>.call () (g j) (fun b=>pass g j (b::out))

theorem queries (g : ℕ→Word) (A : Word→Bool) (j : ℕ) (out : Word) :
    ReductionCalls.queries A (pass g j out)=(List.range j).reverse.map g := by
  induction j generalizing out with
  | zero=>rfl
  | succ j ih=>simp [pass,ReductionCalls.queries,List.range_succ,ih]

theorem answers (g : ℕ→Word) (A : Word→Bool) (n j : ℕ) (out : Word)
    (valid : ∀i<j,A (g i)=n.testBit i) :
    ReductionCalls.result A (pass g j out)=out.reverse++BinaryCounter.serial n j := by
  induction j generalizing out with
  | zero=>simp [pass,ReductionCalls.result,BinaryCounter.serial]
  | succ j ih=>
    simp only [pass,ReductionCalls.result]
    rw [ih _ (fun i hi=>valid i (by omega)),valid j (by omega)]
    simp [BinaryCounter.serial,List.append_assoc]

def count (growth : ℕ→ℕ) (r : Raw→Bool) (m : Payload.Program) (x : Word) :=
  let A := (Payload.scheme growth).oracle r
  m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (Payload.clock m x.length)

theorem all (growth : ℕ→ℕ) (r : Raw→Bool) (m : Payload.Program) (x : Word) :
    let T := Payload.clock m x.length
    let A := (Payload.scheme growth).oracle r
    let plan := pass (address growth m x) (T+1) []
    ReductionCalls.result A plan=CircuitEncoding.Code.field (T+1) (count growth r m x) ∧
      (ReductionCalls.queries A plan).length=T+1 := by
  let T := Payload.clock m x.length
  let value := count growth r m x
  let A := (Payload.scheme growth).oracle r
  have fit : value<2^(T+1) := by
    have le : value≤2^T := m.2.2.1.count_bound .. 
    rw [pow_succ];have pos := Nat.two_pow_pos T;omega
  constructor
  · have h := answers (address growth m x) A value (T+1) [] (fun i _=>Payload.original growth r m (some i) x)
    simpa [BinaryCounter.field value (T+1) fit] using h
  · simp [queries]

theorem exact_integer (growth : ℕ→ℕ) (r : Raw→Bool) (m : Payload.Program) (x : Word) :
    let T := Payload.clock m x.length
    let A := (Payload.scheme growth).oracle r
    CircuitEncoding.Code.readNumber (T+1) (ReductionCalls.result A (pass (address growth m x) (T+1) []))=
      some (count growth r m x,[]) := by
  let T := Payload.clock m x.length
  let v := count growth r m x
  have bound : v≤2^T := m.2.2.1.count_bound .. 
  have cap : v<2^(T+1) := by rw [pow_succ];have pos := Nat.two_pow_pos T;omega
  dsimp only
  rw [(all growth r m x).1]
  simpa using CircuitEncoding.Code.read_field (T+1) v cap []

theorem width (m : Payload.Program) (n j : ℕ) (fit : j≤Payload.clock m n) :
    Fields.width j≤m.2.2.2*Fields.width (n+2)+1 := by
  let k := m.2.2.2
  let w := Fields.width (n+2)
  have source : n+2≤2^w := (Fields.width_pos _).le
  have u : j≤(2^w)^k := fit.trans (Nat.pow_le_pow_left source _)
  rw [←pow_mul,Nat.mul_comm w] at u
  apply Sparse.width_of_lt _ _ (Nat.succ_pos _)
  rw [pow_succ];have h := Nat.two_pow_pos (k*w);change j<2^(k*w)*2;omega

theorem payload_length (m : Payload.Program) (x : Word) (j : ℕ) (fit : j≤Payload.clock m x.length) :
    (Payload.request m (some j) x).word.length≤x.length+(2*Fields.width (Encodable.encode m)+2)+
      (2*(m.2.2.2*Fields.width (x.length+2)+1)+1) := by
  rw [Payload.count_size]
  have h := width m x.length j fit
  omega

end Paper7.CircuitLanguages.Relativized.CountDigits
#print axioms Paper7.CircuitLanguages.Relativized.CountDigits.exact_integer
#print axioms Paper7.CircuitLanguages.Relativized.CountDigits.payload_length
