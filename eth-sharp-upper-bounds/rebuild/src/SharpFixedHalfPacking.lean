import SharpFixedTruthTable
namespace SharpETH.Fixed

/-- Tag the first occurrence of any edge false and later ones true. This
uses only equality and the supplied physical traversal order. -/
def tagOccurrences [DecidableEq W] (seen : List W) : List W → List (W × Bool)
  | [] => []
  | w::rest => (w,decide (w ∈ seen)) :: tagOccurrences (w::seen) rest

theorem tag_projection [DecidableEq W] (seen xs : List W) :
    (tagOccurrences seen xs).map Prod.fst = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons w xs ih => simp [tagOccurrences,ih]

theorem tag_one_count [DecidableEq W] (seen xs : List W) (w : W) :
    (tagOccurrences seen xs).count (w,true) = xs.count w -
      (if w ∈ seen then 0 else 1) := by
  induction xs generalizing seen with
  | nil => simp [tagOccurrences]
  | cons q xs ih =>
    by_cases e : q=w
    · subst q
      by_cases h : w ∈ seen
      · simp [tagOccurrences,h,ih]
      · simp [tagOccurrences,h,ih]
    · have en : w ≠ q := fun h => e h.symm
      simp [tagOccurrences,e,en,ih]

theorem tag_zero_count [DecidableEq W] (seen xs : List W) (w : W) :
    (tagOccurrences seen xs).count (w,false) =
      (if w ∉ seen ∧ w ∈ xs then 1 else 0) := by
  induction xs generalizing seen with
  | nil => simp [tagOccurrences]
  | cons q xs ih =>
    by_cases e : q=w
    · subst q
      by_cases h : w ∈ seen <;> simp [tagOccurrences,ih,h]
    · have en : w ≠ q := fun h => e h.symm
      simp [tagOccurrences,e,en,ih]

theorem two_occurrences_exact_halves [DecidableEq W] (xs : List W) (w : W)
    (h : xs.count w=2) (b : Bool) : (tagOccurrences [] xs).count (w,b)=1 := by
  cases b
  · have mem : w ∈ xs := List.count_pos_iff.mp (by omega)
    simpa [mem] using tag_zero_count [] xs w
  · simp [tag_one_count,h]

#print axioms tag_projection
#print axioms tag_one_count
#print axioms tag_zero_count
#print axioms two_occurrences_exact_halves
end SharpETH.Fixed

