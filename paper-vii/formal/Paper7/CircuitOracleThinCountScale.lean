import Paper7.CircuitOracleThinCountBudget

/-! The runtime-dependent binary index contributes at most a fixed
multiple of n+3 to each payload. One common exponential envelope
therefore bounds all growth pads, including the one for the top bit. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling
open ReductionLanguages
def factor (m : Payload.Program) := 2*m.2.2.2+2*Fields.width (Encodable.encode m)+10
def base (m : Payload.Program) (n : ℕ) := factor m*(n+3)
def peak (w : ℕ→ℕ) (m : Payload.Program) (n : ℕ) := ThinInput.value w 0 (base m n)
def scale (w : ℕ→ℕ) (m : Payload.Program) (n : ℕ) := n+2^(4*peak w m n)
abbrev B (w : ℕ→ℕ) (m : Payload.Program) := Bound (scale w m) (Payload.clock m)

theorem fits (m : Payload.Program) (n j : ℕ) (valid : j≤Payload.clock m n) : sourceSize m n j≤base m n := by
  let k:=m.2.2.2
  let a:=Fields.width (Encodable.encode m)
  have h:=CountDigits.width m n j valid
  have c : Fields.width (n+2)≤n+3:=Nat.add_le_add_right (Nat.log2_le_self _) 1
  have v : Fields.width j≤k*(n+3)+1:=h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ c) _)
  change n+(2*a+2)+(2*Fields.width j+1)≤(2*k+2*a+10)*(n+3)
  nlinarith only [v,Nat.zero_le (a*n),Nat.zero_le n,Nat.zero_le a]

theorem raw (w : ℕ→ℕ) (m : Payload.Program) : B w m (fun n _=>n) :=
  Bound.scale.dominated (fun n _ _=>Nat.le_add_right n _)
theorem clock (w : ℕ→ℕ) (m : Payload.Program) : B w m (fun n _=>Payload.clock m n) :=
  ((raw w m).add (Bound.constant 2)).pow _
theorem index (w : ℕ→ℕ) (m : Payload.Program) : B w m (fun _ j=>j) :=
  (clock w m).dominated (fun _ _ h=>h)
theorem width_poly : PolyBound Fields.width :=
  (PolyBound.identity.add (PolyBound.constant 1)).dominated (fun n=>Nat.add_le_add_right (Nat.log2_le_self n) 1)
theorem source (w : ℕ→ℕ) (m : Payload.Program) : B w m (sourceSize m) := by
  unfold sourceSize
  exact ((raw w m).add (Bound.constant _)).add (((Bound.constant 2).mul (Bound.comp width_poly (index w m))).add (Bound.constant 1))
theorem packet (w : ℕ→ℕ) (m : Payload.Program) : B w m (packetSize m) :=
  (((Bound.constant 2).mul (source w m)).add (Bound.constant 2)).add (clock w m)
theorem capacity {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (m : Payload.Program) :
    B w m (fun n j=>2^(4*ThinInput.value w 0 (sourceSize m n j))) := by
  apply Bound.scale.dominated
  intro n j hj
  apply le_trans _ (Nat.le_add_left _ n)
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  apply h.mono
  unfold ThinInput.square ThinInput.base
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (fits m n j hj) 0) 2) 2
theorem value {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (m : Payload.Program) :
    B w m (fun n j=>ThinInput.value w 0 (sourceSize m n j)) := by
  apply (capacity h m).dominated
  intro n j _
  apply (Nat.lt_two_pow_self (n:=ThinInput.value w 0 (sourceSize m n j))).le.trans
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem address {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (m : Payload.Program) :
    B w m (addressSize w m) := (packet w m).add (capacity h m)
theorem actual_clock (w : ℕ→ℕ) (m : Payload.Program) :
    B w m (fun n _=>PowerCounter.clock (n+2) m.2.2.2) := by
  apply (((Bound.constant (m.2.2.2+1)).mul (((Bound.constant 10).mul ((raw w m).add (Bound.constant 2))).add (Bound.constant 6))).mul (clock w m)).dominated
  intro n _ _
  exact PowerCounter.clock_bound (n+2) _ (by omega)
end Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling.capacity
