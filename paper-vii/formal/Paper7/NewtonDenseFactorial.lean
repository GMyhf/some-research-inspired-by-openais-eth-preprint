import Paper7.NewtonDenseTriangle
import Mathlib.Data.Nat.Size

/-! Shared public factorial tables. The stripping pass repeatedly tests the
least bit and halves a positive even integer. Only the odd part is multiplied
in the working residue word. -/

namespace Paper7.DenseNewton

open Paper7.FinitePrecision

structure Split where
  twos : ℕ
  oddPart : ℕ
  tests : ℕ

def strip : ℕ → ℕ → Split
  | 0, n => ⟨0, n, 0⟩
  | fuel+1, n =>
    if n % 2 = 0 then
      let s := strip fuel (n/2)
      ⟨s.twos+1, s.oddPart, s.tests+1⟩
    else ⟨0, n, 1⟩

theorem strip_spec (fuel n : ℕ) (pos : 0<n) (fits : n<2^fuel) :
    n=2^(strip fuel n).twos*(strip fuel n).oddPart ∧ Odd (strip fuel n).oddPart ∧
      (strip fuel n).tests ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp at fits; omega
  | succ fuel ih =>
    rw [pow_succ] at fits
    by_cases even : n%2=0
    · have half : 0<n/2 := by omega
      obtain ⟨eq, odd, bound⟩ := ih (n/2) half (by omega)
      simp only [strip, if_pos even]
      refine ⟨?_, odd, by omega⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^(strip fuel (n/2)).twos*(strip fuel (n/2)).oddPart) := congrArg (2*·) eq
        _ = _ := by rw [pow_succ]; ring
    · simp only [strip, if_neg even, pow_zero, one_mul, true_and]
      exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩

structure Factor (K : ℕ) where
  twos : ℕ
  unit : Word K

def Represents (f : Factor K) (n : ℕ) : Prop :=
  ∃ u : ℕ, Odd u ∧ n=2^f.twos*u ∧ f.unit=(u : Word K)

def one (K : ℕ) : Factor K := ⟨0, 1⟩

def combine (a b : Factor K) : Factor K := ⟨a.twos+b.twos, a.unit*b.unit⟩

theorem one_represents (K : ℕ) : Represents (one K) 1 :=
  ⟨1, odd_one, by simp [one], by simp [one]⟩

theorem combine_represents {a b : Factor K} {m n : ℕ}
    (ha : Represents a m) (hb : Represents b n) : Represents (combine a b) (m*n) := by
  obtain ⟨u, hu, rfl, eu⟩ := ha
  obtain ⟨v, hv, rfl, ev⟩ := hb
  exact ⟨u*v, hu.mul hv, by simp only [combine, pow_add]; ring, by simp [combine, eu, ev]⟩

structure FactorTable (K n : ℕ) where
  entries : Vector (Factor K) (n+1)
  modularProducts : ℕ
  bitTests : ℕ

def factorials (K : ℕ) : (n : ℕ) → FactorTable K n
  | 0 => ⟨#v[one K], 0, 0⟩
  | n+1 =>
    let old := factorials K n
    let s := strip (n+1).size (n+1)
    let f : Factor K := ⟨s.twos, s.oddPart⟩
    ⟨old.entries.push (combine old.entries[n] f), old.modularProducts+1, old.bitTests+s.tests⟩

theorem factorials_value (K n : ℕ) (i : Fin (n+1)) :
    Represents ((factorials K n).entries[i]) i.val.factorial := by
  induction n with
  | zero =>
    have hi : i=0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa [factorials] using one_represents K
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have s := strip_spec (n+1).size (n+1) (by omega) (Nat.lt_size_self _)
      let f : Factor K := ⟨(strip (n+1).size (n+1)).twos, (strip (n+1).size (n+1)).oddPart⟩
      have hr : Represents f (n+1) := ⟨_, s.2.1, s.1, rfl⟩
      have hp := combine_represents (ih (Fin.last n)) hr
      simpa [factorials, f, Nat.factorial_succ, Nat.mul_comm] using hp
    · simpa [factorials, Vector.getElem_push] using ih j

theorem factorials_cost (K n : ℕ) :
    (factorials K n).modularProducts = n ∧
      (factorials K n).bitTests ≤ n*n.size := by
  induction n with
  | zero => simp [factorials]
  | succ n ih =>
    have s := (strip_spec (n+1).size (n+1) (by omega) (Nat.lt_size_self _)).2.2
    simp only [factorials]
    refine ⟨by rw [ih.1], ?_⟩
    have h := Nat.mul_le_mul_left n (Nat.size_le_size (Nat.le_succ n))
    calc
      _ ≤ n*(n+1).size+(n+1).size := Nat.add_le_add (ih.2.trans h) s
      _ = _ := by ring

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.strip_spec
#print axioms Paper7.DenseNewton.factorials_value
#print axioms Paper7.DenseNewton.factorials_cost
