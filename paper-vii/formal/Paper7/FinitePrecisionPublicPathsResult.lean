import Paper7.FinitePrecisionPublicPathsBinary
import Paper7.FinitePrecisionPublicPathsScan
import Paper7.FinitePrecisionPublicPathsValuation
import Paper7.FinitePrecisionErrorBinarySemantics

/-! End-to-end compilation from the measured live demands. Divisibility
of exact integer values is needed for the binary field interpretation
only on shifts retained by the chosen output. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace WordSimulation BinaryPanel
variable {I K : Type} [Field K] [CharZero K] {n : ℕ}

def LiveLegal (x : I→ℤ) : {n : ℕ} → Program (Op I) n → (Fin n→Option ℕ) → Prop
  | _,.empty,_ => True
  | _,.push p g,need => LiveLegal x p (need∘Fin.succ) ∧
    ∀r,need 0=some r → g.Legal (p.run (Op.integer x))

theorem original_field (p : Program (Op I) n) (x : I→ℤ) (need : Fin n→Option ℕ)
    (closed : Closed p need) (legal : LiveLegal x p need) (i : Fin n) (b : ℕ)
    (live : need i=some b) :
    p.run (Op.field (fun j => (x j:K))) i=((p.run (Op.integer x) i:ℤ):K) := by
  induction p generalizing b with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases (fun h => ?_) (fun j h => ih _ closed.1 legal.1 j b h) i live
    have prev (j) (s : ℕ) (step : edge g j=some s) :
        p.run (Op.field (fun j => (x j:K))) j=((p.run (Op.integer x) j:ℤ):K) := by
      obtain ⟨r,eq,_⟩ := closed.2 b h j s step
      exact ih _ closed.1 legal.1 j r eq
    have localEq : g.field (fun j => (x j:K)) (p.run (Op.field (fun j => (x j:K))))=
        g.field (fun j => (x j:K)) (fun j => ((p.run (Op.integer x) j:ℤ):K)) := by
      cases g with
      | input i | constant z => rfl
      | ring o i j =>
        cases o <;> simp only [Op.field,prev i 0 (by simp [edge]),prev j 0 (by simp [edge])]
      | shift i s => simp only [Op.field,prev i s (by simp [edge])]
    exact localEq.trans (g.field_integer x _ (legal.2 b h))

def fromScan (p : Program (Op I) n) (out : Fin n) (target : ℕ) :
    Program (BinaryTrace.Gate I (peak target (measured p out).bank.get)) n :=
  label target _ p _ (width_le_peak target _)

theorem source_result (p : Program (Op I) n) (out : Fin n) (target : ℕ) (x : I→ℤ)
    (v : Val (K:=K)) (two : v 2=(1:WithTop ℤ)) (legal : LiveLegal x p (longest p out)) :
    let digits := measured p out
    let prog := fromScan p out target
    let w := outputWord prog x out
    digits.visits=n ∧ digits.updates≤2*n ∧
      repr w≡p.run (Op.integer x) out [ZMOD (2:ℤ)^target] ∧
      Error v (target:ℤ) (repr w:K) (p.run (Op.field (fun j => (x j:K))) out) ∧
      (compile prog).gates≤n*(32*(peak target digits.bank.get+1)^2) := by
  obtain ⟨bank,visits,updates⟩ := measured_exact p out
  have real := original_field (K:=K) p x (longest p out) (sweep_closed p (seed out)) legal out 0
    (longest_self p out)
  let answer (f : Fin n→Option ℕ) : ℤ := BinaryTrace.repr (outputWord (label target (peak target f) p f
    (width_le_peak target f)) x out)
  have same := congrArg answer (funext bank)
  have integer : repr (outputWord (fromScan p out target) x out)≡p.run (Op.integer x) out [ZMOD (2:ℤ)^target] := by
    change answer (measured p out).bank.get≡_ [ZMOD _]
    rw [same]
    change repr (outputWord (labeled p out target) x out)≡_ [ZMOD _]
    rw [outputWord_value]
    exact word_output p out target x
  refine ⟨visits,updates,integer,?_,compile_cost _⟩
  rw [real]
  exact congruence_error v two _ _ _ integer

theorem missing_digit (p : ℕ) : (2:ℤ)∣0 ∧ (2:ℤ)∣(2:ℤ)^(p+1) ∧
    (0:ℤ)≡(2:ℤ)^(p+1) [ZMOD (2:ℤ)^(p+1)] ∧
    ¬ (0:ℤ)/2≡(2:ℤ)^(p+1)/2 [ZMOD (2:ℤ)^(p+1)] := by
  have big : (2:ℤ)^(p+1)=(2:ℤ)^p*2 := pow_succ _ _
  have pos : 0<(2:ℤ)^p := by positivity
  have smaller : (2:ℤ)^p<(2:ℤ)^(p+1) := by rw [big]; omega
  have half : (2:ℤ)^(p+1)/2=(2:ℤ)^p := by rw [big,Int.mul_ediv_cancel _ (by decide : (2:ℤ)≠0)]
  refine ⟨dvd_zero _,⟨(2:ℤ)^p,big.trans (mul_comm ..)⟩,?_,?_⟩
  · simp [Int.ModEq]
  · rw [half,Int.zero_ediv]
    change ¬(0:ℤ)%((2:ℤ)^(p+1))=(2:ℤ)^p%((2:ℤ)^(p+1))
    rw [Int.zero_emod,Int.emod_eq_of_lt pos.le smaller]
    omega

end Paper7.NumericalPrecision.PublicPaths
#print axioms Paper7.NumericalPrecision.PublicPaths.source_result
#print axioms Paper7.NumericalPrecision.PublicPaths.missing_digit
