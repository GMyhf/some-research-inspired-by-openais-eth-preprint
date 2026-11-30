import CP131.ActualCriticalPath

/-! Countermodel to the scalar inference from an all-legal-children stage
contract to an observed-path charge. The execution is an original typed
Code with two regions. This result does not assert failure of the specific
bare-file implementation of Dynamic.regional. -/
namespace Paper7.RegionHierarchy.StageInterfaceCounterexample

open ReductionCalls ActualCriticalPath

def dag : Diagram 2 where
  children v := if v = 1 then [0] else []
  earlier := by
    intro v u hit
    by_cases one : v = 1
    · subst v
      simp at hit
      subst u
      decide
    · simp [one] at hit

def width (_ : Fin 2) : ℕ := 0
def pins (v : Fin 2) : Interface width v := fun i => Fin.elim0 i

def waitSteps {Q : Type} : ℕ → Plan Unit Q (List Bool) (List Bool)
  | 0 => .done () []
  | n+1 => .localStep () (waitSteps n)

theorem no_queries {Q : Type} (answer : Q → List Bool) (n : ℕ) :
    queries answer (waitSteps n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem work {Q : Type} (answer : Q → List Bool) (n : ℕ) :
    localWork answer (waitSteps n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + localWork answer (waitSteps n) = n+1
    omega

def program (n : ℕ) : Code dag width Unit := ⟨fun _ _ => waitSteps n⟩

theorem real_fee (n : ℕ) (v : Fin 2) (x : Interface width v) :
    (program n).fee v x = n := by
  conv_lhs => rw [Code.fee]
  change localWork _ (waitSteps n) + 2 * (queries _ (waitSteps n)).length +
    ((queries _ (waitSteps n)).map _).sum = n
  rw [work, no_queries]
  simp

def privateCap (n : ℕ) (v : Fin 2) := if v = 0 then n else 0

/-- The numerical premise in which all legal children must meet F before
the parent receives its local upper bound, with P=1 and a zero toll. -/
def scalarStage (n : ℕ) : Prop :=
  ∀ (v : Fin 2) (x : Interface width v) (F : ℕ),
    (∀ r : Request dag width v, (program n).fee r.dst r.bits ≤ F) →
    (program n).fee v x ≤ 1 + privateCap n v + F

theorem all_legal_stage (n : ℕ) : scalarStage n := by
  intro v x F every
  rw [real_fee]
  fin_cases v
  · change n ≤ 1 + n + F
    omega
  · let request : Request dag width 1 := ⟨0, by decide, pins 0⟩
    have h := every request
    rw [real_fee] at h
    omega

theorem local_heights (n : ℕ) (v : Fin 2) : privateCap n v ≤ 2 ^ privateCap n v :=
  (Nat.lt_two_pow_self).le

theorem only_root {n : ℕ} {e : Fin 2} {xs : List (Fin 2)}
    (p : Visits (program n) 1 (pins 1) e xs) : e = 1 ∧ xs = [1] := by
  cases p with
  | stop => exact ⟨rfl, rfl⟩
  | next req issued tail =>
    change req ∈ queries (program n).answer (waitSteps n) at issued
    rw [no_queries] at issued
    contradiction

/-- For every coefficient k the scalar all-children contract holds, but no
actual prefix reaches the high-budget child. Taking the zero regional tolls
and log₂ U=1, the root work exceeds the bound computed on every actual prefix. -/
theorem no_actual_bound (k : ℕ) :
    ∃ n : ℕ, scalarStage n ∧ (∀ v, privateCap n v ≤ 2 ^ privateCap n v) ∧
      (0 : Fin 2) ∈ dag.children 1 ∧
      ∀ e xs, Visits (program n) 1 (pins 1) e xs →
        e = 1 ∧ xs = [1] ∧
        2 ^ (privateCap n e + k * xs.length) < (program n).fee 1 (pins 1) := by
  let n := 2 ^ k + 1
  refine ⟨n, all_legal_stage n, local_heights n, by decide, ?_⟩
  intro e xs path
  obtain ⟨rfl, rfl⟩ := only_root path
  refine ⟨rfl, rfl, ?_⟩
  rw [real_fee]
  change 2 ^ (0 + k * 1) < 2 ^ k + 1
  simp

end Paper7.RegionHierarchy.StageInterfaceCounterexample

#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.dag
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.width
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.pins
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.waitSteps
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.no_queries
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.work
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.program
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.real_fee
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.privateCap
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.scalarStage
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.all_legal_stage
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.local_heights
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.only_root
#print axioms Paper7.RegionHierarchy.StageInterfaceCounterexample.no_actual_bound
