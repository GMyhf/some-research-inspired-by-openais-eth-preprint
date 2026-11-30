import GreedySemantics
import Mathlib.Data.Fintype.Pi

namespace ETHSharpOuter.Greedy
open scoped BigOperators

abbrev Trial (m p : ℕ) := Fin p → Fin m × Bool

theorem trial_count (m p : ℕ) : Fintype.card (Trial m p) = (2*m)^p := by
  simp [Trial, Nat.mul_comm]

/-- Each slot matters before reduction to an F2 row, even repeated slots
or zero coefficients. This Boolean evaluator is common-zero semantics. -/
def rowPass {m p : ℕ} (violated : Fin m → Bool) (a : Trial m p) : Prop :=
  Even ((Finset.univ.filter (fun j => (a j).2 && violated (a j).1)).card)

instance {m p : ℕ} (violated : Fin m → Bool) (a : Trial m p) :
    Decidable (rowPass violated a) := by unfold rowPass; infer_instance

theorem rowPass_satisfying {m p : ℕ} (a : Trial m p) : rowPass (fun _ => false) a := by
  simp [rowPass]

def survivors {X : Type*} (vs : X → Fin m → Bool) (system : List (Trial m p)) (source : List X) : List X :=
  source.filter (fun x => system.all (fun trial => decide (rowPass (vs x) trial)))

theorem survivors_append {X : Type*} (vs : X → Fin m → Bool) (system : List (Trial m p))
    (source : List X) (trial : Trial m p) :
    survivors vs (system ++ [trial]) source =
      (survivors vs system source).filter (fun x => decide (rowPass (vs x) trial)) := by
  unfold survivors
  rw [List.filter_filter]
  congr 1
  funext x
  simp [List.all_append, Bool.and_comm]

/-- The average-bound arithmetic used by a greedy round, without scoring
under an oracle that assumes all inputs already describe the final clause set. -/
theorem shrink_via_candidate_sum {R : Type*}
    (baseline residual : ℕ) (badScore : R → ℕ) (head : R) (tail : List R)
    (cross : 4 * ((head :: tail).map badScore).sum ≤
       3 * residual * (head :: tail).length) :
    4 * badScore (firstMin (fun r => baseline + badScore r) head tail) ≤ 3*residual := by
  let S := head :: tail
  let z := badScore (firstMin (fun r => baseline + badScore r) head tail)
  have hmin (r : R) (hr : r ∈ S) : z ≤ badScore r :=
    minimum_full_counts head tail baseline badScore r hr
  have helper (L : List R) (h : ∀ r ∈ L, r ∈ S) : L.length*z ≤ (L.map badScore).sum := by
    induction L with
    | nil => simp
    | cons r rs ih =>
      have one := hmin r (h r (by simp))
      have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      omega
  have B := Nat.mul_le_mul_left 4 (helper S (fun _ h => h))
  have h : S.length * (4*z) ≤ S.length * (3*residual) := by
    have q := B.trans cross
    convert q using 1 <;> ring
  apply Nat.le_of_mul_le_mul_left h
  simp [S]

def coefficientTrial {m p : ℕ} (keys : Fin p → Fin m) (coeff : Fin p → Bool) : Trial m p :=
  fun j => (keys j, coeff j)

theorem count_as_sum {m p : ℕ} (violated : Fin m → Bool)
    (keys : Fin p → Fin m) (coeff : Fin p → Bool) :
    (Finset.univ.filter (fun j => ((coefficientTrial keys coeff) j).2 &&
      violated ((coefficientTrial keys coeff) j).1)).card =
      ∑ j : Fin p, if (coeff j && violated (keys j)) = true then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [coefficientTrial]

theorem flip_pass_iff {m p : ℕ} (violated : Fin m → Bool)
    (keys : Fin p → Fin m) (coeff : Fin p → Bool) (hit : Fin p)
    (hh : violated (keys hit) = true) :
    rowPass violated (coefficientTrial keys (Function.update coeff hit (!coeff hit))) ↔
      ¬ rowPass violated (coefficientTrial keys coeff) := by
  classical
  unfold rowPass
  rw [count_as_sum, count_as_sum]
  let term := fun (c : Fin p → Bool) (j : Fin p) => if (c j && violated (keys j)) = true then (1 : ℕ) else 0
  change Even (∑ j : Fin p, term (Function.update coeff hit (!coeff hit)) j) ↔
    ¬ Even (∑ j : Fin p, term coeff j)
  have hsum :
      (∑ j ∈ Finset.univ.erase hit, term (Function.update coeff hit (!coeff hit)) j) =
        ∑ j ∈ Finset.univ.erase hit, term coeff j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [term, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ hit),
    ← Finset.sum_erase_add (f := term coeff) _ (Finset.mem_univ hit), hsum]
  simp only [term, Function.update_self, hh, Bool.and_true]
  cases coeff hit <;> simp [Nat.even_iff] <;> omega

private def flip {p : ℕ} (j : Fin p) (x : Fin p → Bool) : Fin p → Bool :=
  Function.update x j (!x j)

private theorem flip_involutive {p : ℕ} (j : Fin p) : Function.Involutive (flip j) := by
  intro x
  funext i
  by_cases hi : i=j
  · subst i; simp [flip]
  · simp [flip,Function.update_of_ne hi]

/-- Once the index list hits a violated clause, exactly half of coefficient
words pass the trial. Repeated clause indices do not affect the pairing. -/
def passingEquivRejecting {m p : ℕ} (violated : Fin m → Bool) (keys : Fin p → Fin m)
    (hit : Fin p) (hh : violated (keys hit) = true) :
    {x // rowPass violated (coefficientTrial keys x)} ≃
      {x // ¬rowPass violated (coefficientTrial keys x)} where
  toFun x := ⟨flip hit x, fun h => (flip_pass_iff violated keys x hit hh).mp h x.property⟩
  invFun x := ⟨flip hit x, (flip_pass_iff violated keys x hit hh).mpr x.property⟩
  left_inv x := Subtype.ext (flip_involutive hit x)
  right_inv x := Subtype.ext (flip_involutive hit x)

theorem exact_half_coefficients {m p : ℕ} (violated : Fin m → Bool) (keys : Fin p → Fin m)
    (hit : Fin p) (hh : violated (keys hit) = true) :
    2 * Fintype.card {x // rowPass violated (coefficientTrial keys x)} = 2^p := by
  let P := fun x => rowPass violated (coefficientTrial keys x)
  have pair := Fintype.card_congr (passingEquivRejecting violated keys hit hh)
  have cover := Fintype.card_congr (Equiv.sumCompl P)
  have E : Fintype.card (Fin p → Bool) = 2^p := by simp
  rw [Fintype.card_sum, E] at cover
  change Fintype.card (Subtype P) = Fintype.card (Subtype fun x => ¬ P x) at pair
  change Fintype.card (Subtype P) + Fintype.card (Subtype fun x => ¬ P x) = 2^p at cover
  change 2 * Fintype.card (Subtype P) = 2^p
  omega

#print axioms exact_half_coefficients
#print axioms flip_pass_iff
#print axioms passingEquivRejecting
#print axioms trial_count
#print axioms rowPass_satisfying
#print axioms survivors_append
#print axioms shrink_via_candidate_sum
end ETHSharpOuter.Greedy




