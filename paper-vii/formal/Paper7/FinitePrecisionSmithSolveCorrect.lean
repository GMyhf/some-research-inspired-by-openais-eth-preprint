import Paper7.FinitePrecisionSmithSolve
import Paper7.FinitePrecisionSmithReadout

/-! The numerical solver selects a particular solution and its supplied
parameters exhaust the affine solution space, including entirely zero pivots. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open TreeDescent.Elimination.Computation

theorem solve_correct {p : ℕ} (n : ℕ) (B : Rect p n n) (b t : Vec p n)
    (solvable : ∃ x, B *ᵥ x = b) : B *ᵥ (solve p n B b t).value=b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let g := (step B).value
    let v := perm g.spot.1 b
    let c := (residualRhs g v).value
    let a := (leading g (v 0) (t 0)).value
    let z := (solve p n g.tail c (lastCoords t)).value
    have h : Correct B g := step_correct B
    obtain ⟨x,hx⟩ := solvable
    obtain ⟨head,tail⟩ := (step_equations h b x).mp hx
    have have_a := (leading_fiber h (v 0) a ⟨_,head⟩).mpr ⟨t 0,rfl⟩
    have have_z := ih g.tail c (lastCoords t) ⟨_,tail⟩
    change B *ᵥ (restore g a z).value = b
    apply (step_equations h b _).mpr
    rw [(restore_values g a z).1,(restore_values g a z).2]
    exact ⟨have_a,have_z⟩

theorem solve_complete {p : ℕ} (n : ℕ) (B : Rect p n n) (b x : Vec p n)
    (solution : B *ᵥ x=b) : ∃ t, (solve p n B b t).value=x := by
  induction n with
  | zero => exact ⟨0,Subsingleton.elim _ _⟩
  | succ n ih =>
    let g := (step B).value
    let v := perm g.spot.1 b
    let c := (residualRhs g v).value
    let y := perm g.spot.2 x
    have h : Correct B g := step_correct B
    obtain ⟨head,tail⟩ := (step_equations h b x).mp solution
    obtain ⟨u,hu⟩ := (leading_fiber h (v 0) (transformedHead g y) ⟨_,head⟩).mp head
    obtain ⟨s,hs⟩ := ih g.tail c (lastCoords y) tail
    refine ⟨Fin.cons u s,?_⟩
    change (restore g (leading g (v 0) u).value (solve p n g.tail c s).value).value=x
    rw [←hu,hs]
    exact restore_unique g x

/-- Run on zero free input and test the output to decide solvability; any supplied
free-input computation contributes its own actual work via bind. -/
theorem established {p n : ℕ} (B : Rect p n n) (b : Vec p n) :
    B *ᵥ (solve p n B b 0).value=b ↔ ∃ x, B *ᵥ x=b :=
  ⟨fun h => ⟨_,h⟩,solve_correct n B b 0⟩

theorem supplied_cost {p n : ℕ} (B : Rect p n n) (b : Vec p n)
    (get : TreeDescent.Elimination.Computation (Vec p n)) :
    (get.bind (solve p n B b)).steps ≤ get.steps+12*(n+1)^3 :=
  Nat.add_le_add_left (solve_cubic _ _ _ _) _

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.solve_correct
#print axioms Paper7.FinitePrecision.SmithDigits.solve_complete
#print axioms Paper7.FinitePrecision.SmithDigits.supplied_cost
