import Paper7.QuadraticVerifierRankCount

/-! The independent masks are generated recursively one coordinate at
a time. No complete table of character masks is stored by the evaluator.
The recursion counts its leaves and bounds all signed partial sums. -/

namespace Paper7.QuadraticVerifier.RankReduction
open scoped BigOperators

def scan : (r : ℕ) → (X r → ℤ) → ℤ
  | 0,f => f Fin.elim0
  | r+1,f => scan r (fun x => f (Fin.cons 0 x)) + scan r (fun x => f (Fin.cons 1 x))

theorem scan_eq : ∀ (r : ℕ) (f : X r → ℤ), scan r f=∑ x,f x
  | 0,f => by
    rw [scan,Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
  | r+1,f => by
    rw [scan,scan_eq r,scan_eq r,←Finset.sum_add_distrib,sum_split _ 0]
    apply Finset.sum_congr rfl
    intro z _
    change f (Fin.cons 0 z)+f (Fin.cons 1 z) = ∑ a : ZMod 2, f ((0:Fin (r+1)).insertNth a z)
    have all : (Finset.univ : Finset F)={0,1} := by decide
    rw [all,Finset.sum_pair (by decide : (0:F)≠1)]
    simp

theorem scan_ones (r : ℕ) : scan r (fun _ => 1)=(2:ℤ)^r := by rw [scan_eq]; simp

theorem scan_abs (r : ℕ) (f : X r→ℤ) {b : ℤ} (bound : ∀ x, |f x|≤b) :
    |scan r f|≤2^r*b := by
  rw [scan_eq]
  calc
    _ ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : X r,b := Finset.sum_le_sum (fun x _ => bound x)
    _ = _ := by simp

def Result.streamValue {rows : List (Poly n)} : Result rows → ℤ
  | .inconsistent _ => 0
  | .reduced d qs _ _ _ _ _ _ _ _ => scan qs.length (fun v => (solve d (weighted qs.get v)).value) / 2^qs.length

theorem Result.stream_eq {rows : List (Poly n)} (R : Result rows) : R.streamValue=R.value := by
  cases R with
  | inconsistent _ => rfl
  | reduced d qs _ _ _ _ _ _ _ _ => simp only [Result.streamValue,Result.value,scan_eq,count,characterSum]

theorem stream_correct (rows : List (Poly n)) : (reduce n rows).streamValue=(zeroSet rows).card :=
  (reduce n rows).stream_eq.trans (count_exact n rows)

theorem scan_bound (qs : List (Poly d)) :
    |scan qs.length (fun v => (solve d (weighted qs.get v)).value)| ≤ 2^(qs.length+d) := by
  rw [pow_add]
  exact scan_abs _ _ (fun _ => by rw [solve_correct]; exact gap_abs_le _)

end Paper7.QuadraticVerifier.RankReduction

#print axioms Paper7.QuadraticVerifier.RankReduction.stream_correct
#print axioms Paper7.QuadraticVerifier.RankReduction.scan_bound
