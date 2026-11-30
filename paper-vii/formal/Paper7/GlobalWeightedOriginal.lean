import Paper7.GlobalWeightedOptimal

/-! GB5 in its original witness-black-box scope, including free local
computation, repeated/shared observations, independent raw-bit charges,
and the failure of the full-cube lower bound on the singleton promise.
-/
namespace Paper7.GlobalWeighted
open scoped BigOperators Classical
open BooleanSection MvPolynomial NormalBarrier.Adaptive

variable {I : Type*}

theorem Query.square_free [Fintype I] [DecidableEq I] (q : Query I) (j : ℕ) :
    ∃ P : Poly I, (∀ i, P.degreeOf i ≤ 1) ∧ P.totalDegree ≤ q.price j ∧
      ∀ x, value P x = bitValue (q.bit j x) :=
  GlobalWeighted.square_free (q.bit j) (q.price j) ⟨q.polynomial j, q.degree j, q.bit_value j⟩

def rawQuery (i : I) : Query I where
  atoms := 1
  offset := 0
  weight := fun _ => 1
  predicate := fun _ => .ask i (.leaf false) (.leaf true)
  allowance := fun _ => 1
  within := fun _ => le_rfl
  positions := {0}

theorem rawQuery_answer (i : I) (x : I → Bool) : (rawQuery i).read x 0 = x i := by
  cases h : x i <;> simp [rawQuery, Query.read, Query.bit, integerSum, LocalTree.run,
    signedBit, residue, h]

theorem rawQuery_price (i : I) : (rawQuery i).price 0 = 1 := by
  apply Nat.le_antisymm
  · simpa using knapsack_uniform (Finset.univ : Finset (Fin 1)) (fun _ => (1:ℤ))
      (fun _ => 1) 0 1 (fun _ _ => le_rfl)
  · change 1 ≤ knapsack (Finset.univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 1) 0
    unfold knapsack
    have hm : ({0} : Finset (Fin 1)) ∈
        ((active Finset.univ (fun _ : Fin 1 => (1:ℤ))).powerset.filter
          (fun U => (∑ a ∈ U, weightPrice (1:ℤ)) ≤ 2^0)) := by
      simp [active, weightPrice, padicValInt.one]
    calc
      1 = ∑ _a ∈ ({0} : Finset (Fin 1)), (1 : ℕ) := by simp
      _ ≤ _ := Finset.le_sup (f := fun U : Finset (Fin 1) => ∑ _a ∈ U, (1 : ℕ)) hm

def parityQuery (M : ℕ) : Query (Fin M) where
  atoms := M
  offset := 0
  weight := fun _ => 1
  predicate := fun i => .ask i (.leaf false) (.leaf true)
  allowance := fun _ => 1
  within := fun _ => le_rfl
  positions := {0}

theorem parity_answer (M : ℕ) (x : Fin M → Bool) :
    (parityQuery M).read x 0 = (population x).testBit 0 := by
  simp only [Query.read, parityQuery, Finset.mem_singleton, if_true, Query.bit]
  have run (i : Fin M) : (LocalTree.ask i (.leaf false) (.leaf true)).run x = x i := by
    cases h : x i <;> simp [LocalTree.run, h]
  simp_rw [run]
  rw [unit_weight_sum, zero_add, signedBit_natural]

theorem singleton_promise (M : ℕ) (x : Fin M → Bool) (h : population x ≤ 1) :
    (parityQuery M).read x 0 = true ↔ ∃ i, x i = true := by
  rw [parity_answer, Nat.testBit_zero, decide_eq_true_eq, ← population_pos]
  omega

theorem singleton_one_call (M : ℕ) :
    ∃ P : Algorithm (Query (Fin M)) (ℕ → Bool),
      (∀ x, population x ≤ 1 → (evaluate Query.read x P = true ↔ ∃ i, x i = true)) ∧
      (∀ x, (path Query.read x P).length = 1) ∧
      ∀ x q, q ∈ path Query.read x P → SingleLegal 0 1 q := by
  refine ⟨.ask (parityQuery M) (fun r => .halt (r 0)), ?_, ?_, ?_⟩
  · intro x hx
    exact singleton_promise M x hx
  · intro x
    rfl
  · intro x q hq
    simp only [path, List.mem_singleton] at hq
    subst q
    exact ⟨rfl,fun _ => le_rfl⟩

#print axioms Query.square_free
#print axioms actual_zero_path
#print axioms single_optimum
#print axioms word_optimum
#print axioms rawQuery_price
#print axioms singleton_one_call
end Paper7.GlobalWeighted
