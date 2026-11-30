import Paper7.CircuitOracleCountOriginalScale
import Paper7.CircuitOracleCountDriverRun

/-! The complete repeated-output machine has one square-root
exponential bound on the original input length. All constants precede
the input and even the choice of raw oracle bits. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountFee
open CountDriver

theorem time (m : Pr) (x : ReductionLanguages.Input) : CountDriver.fee m x≤total m.2.2.2 (envelope m x.1) := by
  let k := m.2.2.2
  let n := x.1
  let T := Payload.clock m n
  let N := envelope m n
  obtain ⟨ni,_,_,_,_⟩ := bounds m n 0 (Nat.zero_le _)
  have rowFee (j : ℕ) (fit : j≤T) : CountDriver.issue m x j≤row k N := by
    obtain ⟨small,num,lab,pay,grow⟩ := bounds m n j fit
    exact CountFee.issue m x j N small num lab pay grow
  have many (j : ℕ) (fit : j≤T+1) : CountDriver.spent m x j≤j*(row k N+1) := by
    induction j with
    | zero=>simp [CountDriver.spent]
    | succ j ih=>
      have step := rowFee j (by omega)
      have tail := ih (by omega)
      rw [CountDriver.spent,Nat.succ_mul];omega
  have count_ : T+1≤(N+2)^k+1 := Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right ni 2) _) 1
  have iterations := (many (T+1) le_rfl).trans (Nat.mul_le_mul_right _ count_)
  have clk : PowerCounter.clock (n+2) k≤clockBound k N :=
    (PowerCounter.clock_bound (n+2) k (Nat.succ_pos _)).trans (by unfold clockBound;gcongr)
  have pre : 2*n+1+1+CountBank.feeInit n k+2 ≤ initial k N := by unfold CountBank.feeInit initial;gcongr
  exact Nat.add_le_add pre iterations

theorem original (m : Pr) : ∃K : ℕ,∀x : ReductionLanguages.Input,
    CountDriver.fee m x≤2^(K*(Fields.root 1 x.1+1)) := by
  obtain ⟨c,d,poly⟩ := polynomial m.2.2.2
  let a := coefficient m
  refine ⟨c+d*(a+1),fun x=>?_⟩
  let s := Fields.root 1 x.1+1
  let z := a*s
  let N := envelope m x.1
  have sPos : 0<s := Nat.succ_pos _
  have exp : N=2^z := rfl
  have lift_ : N+1≤2^(z+1) := by rw [exp,pow_succ];have h := Nat.two_pow_pos z;omega
  have cf : c≤2^c := (Nat.lt_two_pow_self (n:=c)).le
  have cost := (time m x).trans (poly N)
  apply (cost.trans (Nat.mul_le_mul cf (Nat.pow_le_pow_left lift_ d))).trans
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have cells := Nat.le_mul_of_pos_right c sPos
  have grow := Nat.le_mul_of_pos_right d sPos
  change c+(a*s+1)*d≤(c+d*(a+1))*s
  nlinarith only [cells,grow]

theorem uniform (m : Pr) :
    ∃K : ℕ,∀(r : Raw→Bool) (x : ReductionLanguages.Input),
      let A := (Payload.scheme SquareMachine.growth).oracle r
      let T := Payload.clock m x.1
      let v := m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
      let R := CountDriver.machine m
      ∃t≤2^(K*(Fields.root 1 x.1+1)),let C := R.execute A 0 (R.initial x) t
        R.command C=.halt ∧ C.head (Fin.last _)=T+1 ∧
        CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>C.tape (Fin.last _) (i.val:ℤ) 0))=some (v,[]) ∧
        (∀i : Fin (T+1),C.tape (Fin.last _) (i.val:ℤ) 1=true) ∧ C.tape (Fin.last _) ((T+1:ℕ):ℤ) 1=false := by
  obtain ⟨K,bound⟩ := original m
  refine ⟨K,fun r x=>?_⟩
  obtain ⟨t,fit,done⟩ := CountDriver.complete m r x
  exact ⟨t,fit.trans (bound x),done⟩

end Paper7.CircuitLanguages.Relativized.Counter.CountFee
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountFee.original
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountFee.uniform
