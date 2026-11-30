import Paper7.CircuitOracleGatePrinterDiagonal
import Paper7.CircuitOracleGatePrinterRates

/-! In the already completed C6a oracle, every fixed deterministic
oracle solver fails the proposed clock even on the promised cubic-size
files. Both its polynomial explicit-size factor and its true query
access use the same original binary file on the same physical machine. -/
namespace Paper7.CircuitLanguages.Relativized.Gates.Lower
open Counter.GatePrinter ReductionLanguages Preparation Filter Asymptotics

def size (w n : ℕ) := 6*n+w*(bits w+2)+4*bits w+9

theorem file_size (w : ℕ→ℕ) (x : Input) : (output w x).1=size (w x.1) x.1 := by
  change (File.write (one (Counter.sourceWord x) (w x.1))).length=_
  rw [File.gate_size]
  simp only [Counter.sourceWord,List.length_ofFn]
  rfl

theorem polynomial_size {w : ℕ→ℕ} (W : PolyBound w) : PolyBound (fun n=>size (w n) n) := by
  have B : PolyBound (fun n=>bits (w n)) := (W.add (PolyBound.constant 4)).dominated (fun n=>width_bound (w n))
  exact (((((PolyBound.constant 6).mul PolyBound.identity).add (W.mul (B.add (PolyBound.constant 2)))).add
    ((PolyBound.constant 4).mul B)).add (PolyBound.constant 9))

def proposed (M : Relativized.Machine q k) (A : Word→Bool) (w : ℕ→ℕ) (a c : ℕ) (r : ℕ→ℝ) (x : Input) :=
  ∃t : ℕ,(t:ℝ)≤(a:ℝ)*((output w x).1:ℝ)^c*(2:ℝ)^(r (w x.1)) ∧ correctFile M A w x t

theorem excluded {scheme : Scheme} (R : Stage.Regime scheme) (D : Decider) (out : Fin D.k)
    (P : ℕ→ℕ) (M : Relativized.Machine q k) (printed : PrintsWithin D out (output R.w) P)
    (poly : PolyBound P) (W : PolyBound R.w) (log : logSmall R.w) (grows : Tendsto R.w atTop atTop)
    (clock : ∀n,R.T n=2^(R.w n/4)) (a c : ℕ) (r : ℕ→ℝ)
    (slower : r =o[atTop] (fun j : ℕ=>(j:ℝ))) :
    ¬∀ᶠn in atTop,∀x : Fin n→Bool,proposed M (scheme.oracle R.full) R.w a c r ⟨n,x⟩ := by
  let S n := a*(size (R.w n) n)^c
  let F n := ⌊(S n:ℝ)*(2:ℝ)^(r (R.w n))⌋₊
  have file : PolyBound S := (PolyBound.constant a).mul ((polynomial_size W).pow c)
  have price : ∀ᶠn in atTop,(F n:ℝ)≤(S n:ℝ)*(2:ℝ)^(r (R.w n)) := Eventually.of_forall (fun _=>Nat.floor_le (by positivity))
  have bound := total poly file log (grows.eventually_ge_atTop 32) (slower.comp_tendsto grows) price
  have reject := diagonal R D out P F M printed (by simpa only [clock] using bound)
  intro H
  apply reject
  filter_upwards [H] with n run
  intro x
  obtain ⟨t,h,cert⟩ := run x
  refine ⟨t,Nat.le_floor ?_,cert⟩
  change (t:ℝ)≤(S n:ℝ)*(2:ℝ)^(r (R.w n))
  simpa only [S,Nat.cast_mul,Nat.cast_pow,file_size] using h

theorem square_lower (M : Relativized.Machine q k) (a c : ℕ) (r : ℕ→ℝ)
    (small : r =o[atTop] (fun j : ℕ=>(j:ℝ))) :
    ¬∀ᶠn in atTop,∀x : Fin n→Bool,proposed M Payload.squareOracle Stage.Square.width a c r ⟨n,x⟩ := by
  have grows : Tendsto Stage.Square.width atTop atTop := tendsto_atTop.2 (fun b=>
    (eventually_ge_atTop (b^2)).mono (fun n h=>Stage.Square.wide n b h))
  have W : PolyBound Stage.Square.width := PolyBound.identity.dominated (RootMachine.at_most 1)
  exact excluded Payload.squareRegime _ _ _ M (physical 1) (polynomial 1) W square_log grows (fun _=>rfl) a c r small

theorem square_cubic (M : Relativized.Machine q k) (a c : ℕ) (r : ℕ→ℝ)
    (small : r =o[atTop] (fun j : ℕ=>(j:ℝ))) :
    ¬∀ᶠn in atTop,∀x : Fin n→Bool,(output Stage.Square.width ⟨n,x⟩).1≤(Stage.Square.width n)^3 →
      (∀y z,(one (List.ofFn x) (Stage.Square.width n)).value Payload.squareOracle y=true →
        (one (List.ofFn x) (Stage.Square.width n)).value Payload.squareOracle z=true → y=z) →
      proposed M Payload.squareOracle Stage.Square.width a c r ⟨n,x⟩ := by
  intro H
  apply square_lower M a c r small
  filter_upwards [H,eventually_ge_atTop (16^2)] with n ok big
  intro x
  apply ok x
  · exact File.cubic (List.ofFn x) _ (Stage.Square.wide n 16 big) (by simpa using (Stage.Square.size n).1)
  · exact fun y z=>File.promised Payload.squareRegime ⟨n,x⟩ y z

end Paper7.CircuitLanguages.Relativized.Gates.Lower
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Lower.square_cubic
