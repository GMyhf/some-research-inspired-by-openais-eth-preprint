import Mathlib.Data.Nat.Digits.Lemmas

namespace Paper7.DiagonalClockAudit
/-- The reader computes exactly these four successive div/mod digits. -/
theorem div_mod_ofDigits (B : ℕ) (L : List ℕ) (i : ℕ) (h : i<L.length)
    (b : 0<B) (lim : ∀ k ∈ L, k<B) :
    Nat.ofDigits B L / B^i % B = L[i] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i b L lim,Nat.ofDigits_mod_eq_head!]
  have rest : 0<(L.drop i).length := by simpa using h
  have eq_head : (L.drop i).head! = (L.drop i)[0] := by
    generalize e : L.drop i = l at rest ⊢
    cases l with
    | nil => simp at rest
    | cons a l => simp
  rw [eq_head]
  simp only [List.getElem_drop,Nat.add_zero]
  exact Nat.mod_eq_of_lt (lim _ (List.getElem_mem _))

#print axioms div_mod_ofDigits
end Paper7.DiagonalClockAudit
