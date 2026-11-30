import Paper7.NativeIntegerCRTWidth

/-! Ascending trial-divisor loop with one binary modulus/answer pair.
Composite candidates and 2 leave that same pair unchanged. -/
namespace Paper7.NativeCRTIteration
open NativeIntegerCRT

def primesBelow (n:ℕ):List ℕ:=(List.range n).filter (fun q=>decide (q.Prime ∧ q≠2))
def state (r:ℕ→ℕ):ℕ→ℕ×ℕ
  | 0=>(1,0)
  | n+1=>let old:=state r n
    if n.Prime ∧ n≠2 then (old.1*n,merge old.1 old.2 (r n) n) else old

theorem member (q n:ℕ):q∈primesBelow n↔q<n ∧ q.Prime ∧ q≠2:=by
  simp only [primesBelow,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem next_list (n:ℕ):primesBelow (n+1)=
    if n.Prime ∧ n≠2 then primesBelow n++[n] else primesBelow n:=by
  simp only [primesBelow,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
  split_ifs <;>simp_all

theorem product (r:ℕ→ℕ) (n:ℕ):(state r n).1=(primesBelow n).prod:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [state,next_list]
    split_ifs <;>simp only [List.prod_append,List.prod_cons,List.prod_nil,Nat.mul_one,ih]

theorem next_unit (r:ℕ→ℕ) (n:ℕ) (prime:n.Prime):(state r n).1%n≠0:=by
  rw [product]
  apply coprime_nonzero _ _ prime
  apply Nat.Coprime.symm
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  obtain ⟨lt,pp,_⟩:=(member p n).mp hp
  exact (Nat.coprime_primes prime pp).mpr (by omega)

theorem complete (r:ℕ→ℕ) (n:ℕ)
    (answers:∀q<n,q.Prime→ q≠2→ r q<q):
    (state r n).2<(state r n).1 ∧
      ∀q<n,q.Prime→ q≠2→ (state r n).2%q=r q:=by
  induction n with
  | zero=>exact ⟨by change 0<1;decide,by intro q h;omega⟩
  | succ n ih=>
    have old:=ih (fun q h hp hn=>answers q (by omega) hp hn)
    by_cases used:n.Prime ∧ n≠2
    · rw [state,if_pos used]
      have step:=merge_small (state r n).1 (state r n).2 (r n) n used.1 old.1
      refine ⟨step,?_⟩
      intro q hq qp qtwo
      by_cases last_:q=n
      · subst q
        exact merge_new _ _ _ _ used.1 (next_unit r n used.1) (answers n (by omega) used.1 used.2)
      · have previous:q<n:=by omega
        have modulus:q∣(state r n).1:=by
          rw [product]
          exact member_divides _ q ((member q n).mpr ⟨previous,qp,qtwo⟩)
        have same:Nat.ModEq (state r n).1 (merge (state r n).1 (state r n).2 (r n) n) (state r n).2:=merge_old ..
        have atq:merge (state r n).1 (state r n).2 (r n) n%q=(state r n).2%q:=same.of_dvd modulus
        exact atq.trans (old.2 q previous qp qtwo)
    · rw [state,if_neg used]
      refine ⟨old.1,?_⟩
      intro q hq qp qtwo
      have previous:q<n:=by
        by_contra outside
        have eq:q=n:=by omega
        subst q
        exact used ⟨qp,qtwo⟩
      exact old.2 q previous qp qtwo

theorem word_bound (B n:ℕ) (r:ℕ→ℕ) (range:n≤NormalBarrier.Isolation.cap B+1):
    (state r n).1<2^(width B):=by
  rw [product]
  apply width_enough B (primesBelow n)
  · intro q hq
    have h:=(member q n).mp hq
    omega
  · exact (List.length_filter_le ..).trans ((show (List.range n).length=n from List.length_range).le.trans range)

end Paper7.NativeCRTIteration
#print axioms Paper7.NativeCRTIteration.complete
#print axioms Paper7.NativeCRTIteration.word_bound
