import Paper7.DivisionElimination
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

namespace Paper7.CircuitDegree

open SharedCircuit MvPolynomial

variable {I F : Type*} [Field F]

theorem formal_degree {n : ℕ} (p : Program (ArithGate I F) n) (i : Fin n) :
    (p.formal.values X i).totalDegree ≤ 2^n := by
  induction p with
  | empty => exact i.elim0
  | @push n p g ih =>
    have hp : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    refine Fin.cases ?_ (fun j => (ih j).trans hp) i
    cases g with
    | input j =>
      change (X (R := F) j).totalDegree ≤ _
      rw [totalDegree_X]
      exact Nat.one_le_two_pow
    | constant c =>
      change (C c : MvPolynomial I F).totalDegree ≤ _
      simp
    | add j k =>
      change (p.formal.values X j+p.formal.values X k).totalDegree ≤ _
      exact (totalDegree_add _ _).trans ((max_le (ih j) (ih k)).trans hp)
    | sub j k =>
      change (p.formal.values X j-p.formal.values X k).totalDegree ≤ _
      exact (totalDegree_sub _ _).trans ((max_le (ih j) (ih k)).trans hp)
    | mul j k =>
      change (p.formal.values X j*p.formal.values X k).totalDegree ≤ _
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ih j) (ih k)).trans (by simp [pow_succ,mul_two]))
    | oneMinus j =>
      change (1-p.formal.values X j).totalDegree ≤ _
      exact (totalDegree_sub _ _).trans ((max_le (by simp) (ih j)).trans hp)

theorem target_degree {n : ℕ} (p : Program (ArithGate I F) n) (u v : Fin n)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d) (hn : H ≠ 0)
    (hB : p.formal.values X v ≠ 0) (hAB : p.formal.values X u = H*p.formal.values X v) :
    d ≤ 2^n := by
  have hd := formal_degree p u
  rw [hAB,totalDegree_mul_of_isDomain hn hB,hH.totalDegree hn] at hd
  omega

theorem binary_size_bound (n d : ℕ) (hd : d ≤ 2^n) : (d+1).size ≤ n+2 := by
  rw [Nat.size_le]
  have hp : 0 < 2^n := Nat.two_pow_pos n
  rw [show n+2 = (n+1)+1 from rfl,pow_succ,pow_succ]
  omega

#print axioms formal_degree
#print axioms target_degree
#print axioms binary_size_bound

end Paper7.CircuitDegree
