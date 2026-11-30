import Paper7.GlobalParitySelectedFour

/-! Chronological meaning of the reverse-counter selector. The first viable
candidate is uniquely characterized by all earlier bits being false. -/
namespace Paper7.GlobalParityModulusFirst
open GlobalParityExactDegree GlobalParityModulusSelection GlobalParitySelectedFour
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
open scoped Classical

theorem maximalAux (fn : Fin r→Bool×ℕ) (l : ℕ) (bound : l≤r) (calls work : ℕ) (i : Fin r)
    (hit : (scanAux fn l bound calls work).hit=some i) :
    i.val<l ∧ ∀j:Fin r,i.val<j.val→j.val<l→(fn j).1=false := by
  induction l generalizing calls work with
  | zero => simp [scanAux] at hit
  | succ l ih =>
    unfold scanAux at hit
    let a:Fin r:=⟨l,bound⟩
    by_cases h : (fn a).1=true
    · rw [if_pos h] at hit
      have eq : a=i := Option.some.inj hit
      subst i;exact ⟨Nat.lt_succ_self _,fun j lo hi=>False.elim (by change l<j.val at lo;omega)⟩
    · rw [if_neg h] at hit
      have rec_:=ih (Nat.le_of_succ_le bound) _ _ hit
      refine ⟨rec_.1.trans (Nat.lt_succ_self _),?_⟩;intro j lo hi
      by_cases eq : j.val=l
      · have same : j=a := Fin.ext eq
        exact same ▸ Bool.eq_false_iff.mpr h
      · exact rec_.2 j lo (by omega)

def First (u : Fin r→Bits (n+1)) (i : Fin r) := Irreducible (modulus (u i)) ∧
  ∀j : Fin r, j < i → ¬Irreducible (modulus (u j))

theorem first_iff (u : Fin r→Bits (n+1)) (i : Fin r) : (select u).hit=some i.rev ↔ First u i := by
  have outcome {t : Fin r} (hit : (select u).hit=some t) : First u t.rev := by
    refine ⟨selected hit,?_⟩;intro j before
    have max_:=maximalAux (fun i=>GlobalParityModulusSelection.check (coeffRow (u i.rev))) r le_rfl 0 0 t hit
    have lt : t<j.rev := by simpa only [Fin.rev_rev] using (Fin.rev_lt_rev.mpr before)
    have bad:=max_.2 j.rev lt j.rev.isLt
    change (GlobalParityModulusSelection.check (coeffRow (u j.rev.rev))).1=false at bad
    rw [Fin.rev_rev] at bad
    intro yes
    have same : (GlobalParityModulusSelection.check (coeffRow (u j))).1=true := (GlobalParityModulusSelection.check_exact _).mpr yes
    exact Bool.noConfusion (bad.symm.trans same)
  constructor
  · intro found;simpa using outcome found
  · intro want
    cases hit : (select u).hit with
    | none =>
      have miss:=((rejected u).mp hit) i
      exact False.elim (miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,want.1⟩))
    | some j =>
      have found:=outcome hit
      have eq : i=j.rev := Eq.symm (le_antisymm (le_of_not_gt (fun lt=>found.2 i lt want.1)) (le_of_not_gt (fun lt=>want.2 _ lt found.1)))
      simp [eq]

#print axioms first_iff
end Paper7.GlobalParityModulusFirst
