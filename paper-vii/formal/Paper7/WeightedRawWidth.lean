import Paper7.WeightedRawAddresses

/-! A measured binary-header routine. The ceil-log loop uses only a test,
increment and right shift of its current integer; the conservative fee at a
round pays padded binary words of length n+1, including ripple carry work.
The value shrinks at every recursive call. -/

namespace Paper7.WeightedRaw.Writer
open BitStream

def widthRun (n : ℕ) : ℕ × ℕ :=
  if h:1<n then
    let t := widthRun ((n+1)/2)
    (t.1+1,t.2+20*(n+1))
  else (0,1)
termination_by n
decreasing_by omega

theorem width_value (n : ℕ) : (widthRun n).1 = addressWidth n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [widthRun]
    split_ifs with h
    · have small : (n+1)/2<n := by omega
      dsimp only
      rw [ih _ small]
      unfold addressWidth
      rw [Nat.clog_of_two_le (n:=n) (by decide) (by omega)]
      congr 2
    · exact (Nat.clog_of_right_le_one (by omega) 2).symm

theorem width_work (n : ℕ) : (widthRun n).2 ≤ 20*(n+1)^2+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [widthRun]
    split_ifs with h
    · have small : (n+1)/2<n := by omega
      have cost := ih _ small
      have a : (n+1)/2+1≤n := by omega
      have square := Nat.pow_le_pow_left a 2
      dsimp only
      nlinarith
    · dsimp only; omega

structure Run where
  tape : Tape
  work : ℕ

def lowRun : ℕ → ℕ → Tape → Run
  | 0,_,tail => ⟨tail,1⟩
  | n+1,x,tail =>
    let a := lowRun n (x/2) tail
    ⟨decide (x%2=1)::a.tape,a.work+3⟩

theorem low_spec (n x : ℕ) (tail : Tape) : lowRun n x tail = ⟨low n x tail,3*n+1⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [lowRun,ih]
    simp only [low,Nat.mul_add,Nat.mul_one]

def unaryRun : ℕ → Tape → Run
  | 0,tail => ⟨false::tail,1⟩
  | n+1,tail => let a := unaryRun n tail; ⟨true::a.tape,a.work+2⟩

theorem unary_spec (n : ℕ) (tail : Tape) : unaryRun n tail = ⟨unary n tail,2*n+1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unaryRun,ih]
    simp only [unary,Nat.mul_add,Nat.mul_one]

def headerRun (n : ℕ) (tail : Tape) : Run :=
  let w := widthRun (n+1)
  let a := lowRun w.1 n tail
  let b := unaryRun w.1 a.tape
  ⟨b.tape,w.2+a.work+b.work+2⟩

theorem header_tape (n : ℕ) (tail : Tape) : (headerRun n tail).tape = header.put n tail := by
  rw [headerRun,low_spec,unary_spec,width_value]
  rfl

theorem header_work (n : ℕ) (tail : Tape) : (headerRun n tail).work ≤ 30*(n+2)^2 := by
  rw [headerRun,low_spec,unary_spec,width_value]
  have a := width_work (n+1)
  have b := Addresses.width_le (n+1)
  dsimp only
  nlinarith

end Paper7.WeightedRaw.Writer
#print axioms Paper7.WeightedRaw.Writer.width_value
#print axioms Paper7.WeightedRaw.Writer.header_work
