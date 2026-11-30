import BinaryLocalVolume

namespace ETHSharpOuter.BinaryLocal

/-- Count exactly the predicate invocations of the first-hit cursor.
This is a specification-level charge, not bit-machine elapsed time. -/
def rankedCharged (test : ℕ → Bool) : ℕ → ℕ → Option ℕ × ℕ
  | 0, _ => (none,0)
  | fuel+1,k =>
    if test k then (some k,1)
    else let r := rankedCharged test fuel (k+1); (r.1,r.2+1)

theorem rankedCharged_refine (test : ℕ → Bool) (fuel k : ℕ) :
    (rankedCharged test fuel k).1 = rankedFind test fuel k ∧
      (rankedCharged test fuel k).2 ≤ fuel := by
  induction fuel generalizing k with
  | zero => simp [rankedCharged, rankedFind]
  | succ fuel ih =>
    unfold rankedCharged rankedFind
    by_cases h : test k = true
    · simp [h]
    · simp only [h]
      have q := ih (k+1)
      exact ⟨q.1, Nat.succ_le_succ q.2⟩

theorem rankedCharged_none_exact (test : ℕ → Bool) (fuel k : ℕ)
    (no : rankedFind test fuel k = none) : (rankedCharged test fuel k).2 = fuel := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    unfold rankedFind at no
    unfold rankedCharged
    by_cases h : test k = true
    · simp [h] at no
    · simp only [h] at no ⊢
      exact congrArg Nat.succ (ih (k+1) no)

theorem rankedCharged_hit_exact (test : ℕ → Bool) (fuel k j : ℕ)
    (hit : rankedFind test fuel k = some j) :
    (rankedCharged test fuel k).2 = j+1-k := by
  induction fuel generalizing k with
  | zero => simp [rankedFind] at hit
  | succ fuel ih =>
    unfold rankedFind at hit
    unfold rankedCharged
    by_cases h : test k = true
    · have he : k=j := by simpa [h] using hit
      subst j
      simp [h]
    · simp only [h] at hit ⊢
      have pre := ranked_hit test fuel (k+1) j hit
      have eq_ := ih (k+1) hit
      change (rankedCharged test fuel (k+1)).2+1 = _
      omega

theorem inner_charge (c d r j : ℕ) :
    (rankedCharged (badAt c d r (matrixAt c d j)) (2^d) 0).2 ≤ 2^d :=
  (rankedCharged_refine _ _ _).2

theorem outer_charge (c d r : ℕ) :
    (rankedCharged (rankedGood c d r) (2^(c*d)) 0).2 ≤ 2^(c*d) :=
  (rankedCharged_refine _ _ _).2

theorem nested_charge (c d r : ℕ) (candidates : List ℕ) (h : candidates.length ≤ 2^(c*d)) :
    (candidates.map (fun j => (rankedCharged (badAt c d r (matrixAt c d j)) (2^d) 0).2)).sum
      ≤ 2^(c*d+d) := by
  have go (cs : List ℕ) :
      (cs.map (fun j => (rankedCharged (badAt c d r (matrixAt c d j)) (2^d) 0).2)).sum
        ≤ cs.length*2^d := by
    induction cs with
    | nil => simp
    | cons j js ih =>
      simpa [Nat.add_mul, Nat.mul_comm, Nat.add_comm] using Nat.add_le_add (inner_charge c d r j) ih
  rw [pow_add]
  exact (go candidates).trans (Nat.mul_le_mul_right _ h)

#print axioms rankedCharged_refine
#print axioms rankedCharged_none_exact
#print axioms rankedCharged_hit_exact
#print axioms inner_charge
#print axioms outer_charge
#print axioms nested_charge

end ETHSharpOuter.BinaryLocal


