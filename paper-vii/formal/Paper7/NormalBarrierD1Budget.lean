import Paper7.NativeDfsTimeEnvelope

/-! Integer time factors used by actual file composition preserve the
original real D1 exponent up to a constant. The arithmetic proof is
independent of the syntax and values of any represented network. -/
noncomputable section
namespace Paper7.NormalBarrier.D1Budget
open NativeDfsActive

def rounded (K s d : ℕ) := ⌈Rate.gain K s d⌉₊

theorem positive (K s d : ℕ) : 0<rounded K s d := by
  have one:(1:ℝ)≤(rounded K s d:ℝ):=(Rate.gain_one ..).trans (Nat.le_ceil _)
  exact_mod_cast one

theorem pay {t R G L P : ℕ} {a : ℝ} (one : 1≤a) (pos : 0<G)
    (time : (t:ℝ)≤(R:ℝ)*(G*L+1:ℕ)*a) (poly : R*(L+1)≤P) :
    t≤(G*⌈a⌉₊)*P := by
  have grow:G*L+1≤G*(L+1):=by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left pos _
  have time' : (t:ℝ)≤(R:ℝ)*(G*(L+1):ℕ)*⌈a⌉₊ := by
    exact time.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr grow) (Nat.cast_nonneg _))
      (Nat.le_ceil _) (zero_le_one.trans one) (by positivity))
  have integral:t≤R*(G*(L+1))*⌈a⌉₊:=by exact_mod_cast time'
  calc
    t≤R*(G*(L+1))*⌈a⌉₊:=integral
    _=(G*⌈a⌉₊)*(R*(L+1)):=by ring
    _≤(G*⌈a⌉₊)*P:=Nat.mul_le_mul_left _ poly

theorem real_bound (K s d : ℕ) : (rounded K s d:ℝ)≤2*Rate.gain K s d := by
  have nonneg:(0:ℝ)≤Rate.gain K s d:=zero_le_one.trans (Rate.gain_one ..)
  have close:(⌈Rate.gain K s d⌉₊:ℝ)<Rate.gain K s d+1:=Nat.ceil_lt_add_one nonneg
  have one:=Rate.gain_one K s d
  change (⌈Rate.gain K s d⌉₊:ℝ)≤2*Rate.gain K s d
  linarith

end Paper7.NormalBarrier.D1Budget
#print axioms Paper7.NormalBarrier.D1Budget.pay
#print axioms Paper7.NormalBarrier.D1Budget.real_bound
