import Paper7.NativeArithmeticThresholdBlock

/-! The actual threshold circuit size is polynomial at the same one
physical polynomial clock, with constants independent of the weight file. -/
namespace Paper7.NativeArithmeticFile.Threshold
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def powerFee : ℕ→Fee
  | 0=>.fixed 1
  | e+1=>.mul (powerFee e) (.add .input (.fixed 1))

theorem power_fee (e N : ℕ) : (powerFee e).eval N=(N+1)^e := by
  induction e with
  | zero=>rfl
  | succ e ih=>simp only [powerFee,Fee.eval,ih,pow_succ]

def sizeFee (K C e : ℕ) : Fee:=
  let s:Fee:=.add (.add (.mul (.fixed 64) (powerFee 2)) (.mul (.fixed C) (powerFee e))) (.fixed 1)
  .mul (.fixed K) (.mul (.mul s s) s)

theorem size_fee (K C e N : ℕ) :
    (sizeFee K C e).eval N=K*(64*(N+1)^2+C*(N+1)^e+1)^3 := by
  simp only [sizeFee,Fee.eval,power_fee,pow_succ,pow_zero,one_mul]

theorem uniform_size (C e : ℕ) : ∃K d : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N → ps.length≤N → (block w n ps N (C*(N+1)^e)).gates≤K*(N+1)^d := by
  obtain ⟨A,price⟩:=block_size
  obtain ⟨K,d,polynomial⟩:=(sizeFee A C e).polynomial
  refine ⟨K,d,?_⟩
  intro w n ps N hn hg
  exact (price w n ps N (C*(N+1)^e) hn hg).trans (by simpa only [size_fee] using polynomial N)

#print axioms uniform_size
end Paper7.NativeArithmeticFile.Threshold
