import Paper7.NewtonDenseWidths

/-! Summed over a factorial prefix, successive successful halvings cost at
most one extra probe per factor. This removes a spurious logarithm from
schoolbook pricing of the stripping pass. -/

namespace Paper7.DenseNewton

theorem strip_linear (fuel x : ℕ) : (strip fuel x).tests≤(strip fuel x).twos+1 := by
  induction fuel generalizing x with
  | zero => simp [strip]
  | succ f ih =>
    by_cases e : x%2=0
    · have t := ih (x/2)
      simp only [strip,if_pos e]
      omega
    · simp [strip,e]

theorem total_bits (K n : ℕ) :
    (factorials K n).bitTests≤n+((factorials K n).entries[n]).twos := by
  induction n with
  | zero => simp [factorials,one]
  | succ n ih =>
    have step := strip_linear (n+1).size (n+1)
    simp only [factorials, Vector.getElem_push, Nat.lt_irrefl, ↓reduceDIte, combine]
    omega

theorem represents_order {K n : ℕ} {f : Factor K} (rep : Represents f n) :
    f.twos=n.factorization 2 := by
  obtain ⟨u,odd,eq,_⟩ := rep
  have nz : u≠0 := fun eq => by simp [eq] at odd
  have notdiv : ¬2 ∣ u := fun d => by
    have rem := Nat.odd_iff.mp odd
    have even := Nat.mod_eq_zero_of_dvd d
    omega
  rw [eq,Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd notdiv,Nat.add_zero]

theorem factorials_linear (K n : ℕ) : (factorials K n).bitTests≤2*n := by
  have t := total_bits K n
  have v := represents_order (factorials_value K n (Fin.last n))
  have l := Nat.factorization_factorial_le_div_pred Nat.prime_two n
  change ((factorials K n).entries[n]).twos=n.factorial.factorization 2 at v
  simp only [Nat.reduceSub,Nat.div_one] at l
  omega

theorem prepare_linear (K : ℕ) (ns : List ℕ) : (prepare K ns).tests≤2*ns.sum := by
  induction ns with
  | nil => simp [prepare]
  | cons n ns ih =>
    have t := factorials_linear K n
    simp only [prepare,List.sum_cons]
    omega

end Paper7.DenseNewton
#print axioms Paper7.DenseNewton.factorials_linear
#print axioms Paper7.DenseNewton.prepare_linear
