import Paper7.GlobalPowerBinary
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.Parity

/-! The signed-box and full finite-field variants use the same actual
original DAG, with the charged binary exponentiation prelude. An arbitrary
observer of the complete old register vector, including its read/branch
trace, is unchanged whenever the input power map fixes the legal input. -/
namespace Paper7.GlobalPower
open SharedCircuit BalancedFactors MvPolynomial
variable {m n : ℕ} {R : Type} [CommRing R]

theorem general_polynomial (e : ℕ) (p : Program (Node (Leaves m R)) n) (i : Fin n) :
    polynomial (generalTransform e p).state.body ((generalTransform e p).keep i) =
      expand e (polynomial p i) := by
  rw [polynomial,general_values e p (fun j => X j) C]
  have hn := run_natural (expand e).toRingHom (Sum.elim (X : Fin m → MvPolynomial (Fin m) R) C) p i
  have inputs : (expand e).toRingHom ∘ Sum.elim (X : Fin m → MvPolynomial (Fin m) R) C =
      Sum.elim (fun i => X i^e) C := by
    funext a
    cases a <;> simp
  rw [inputs] at hn
  exact hn.symm

theorem general_killed (e D : ℕ) (large : D<e) (p : Program (Node (Leaves m R)) n)
    (i : Fin n) (k : ℕ) (positive : 0<k) (small : k≤D) :
    homogeneousComponent k (polynomial (generalTransform e p).state.body
      ((generalTransform e p).keep i)) = 0 := by
  rw [general_polynomial]
  exact homogeneous_zero _ _ _ positive (small.trans_lt large)

theorem fixed_registers (e : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → R) (fixed : ∀j,(x j)^e=x j) :
    (fun i => (generalTransform e p).state.body.run
      (Node.value (Sum.elim x id)) ((generalTransform e p).keep i)) =
      p.run (Node.value (Sum.elim x id)) := by
  funext i
  have h := general_values e p x (RingHom.id R) i
  simp_rw [fixed] at h
  simpa using h

theorem fixed_observation {T : Type*} (e : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → R) (fixed : ∀j,(x j)^e=x j) (observe : (Fin n → R) → T) :
    observe (fun i => (generalTransform e p).state.body.run
      (Node.value (Sum.elim x id)) ((generalTransform e p).keep i)) =
      observe (p.run (Node.value (Sum.elim x id))) :=
  congrArg observe (fixed_registers e p x fixed)

theorem boolean_observation {T : Type*} (b : ℕ) (p : Program (Node (Leaves m R)) n)
    (x : Fin m → Bool) (observe : (Fin n → R) → T) :
    observe (fun i => (transform b p).state.body.run
      (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id)) ((transform b p).keep i)) =
      observe (p.run (Node.value (Sum.elim (fun j => BooleanSection.bitValue (x j)) id))) :=
  congrArg observe (funext (boolean_registers b p x))

theorem signed_fixed (e : ℕ) (odd : Odd e) (x : R) (hx : x=0 ∨ x=1 ∨ x= -1) : x^e=x := by
  rcases hx with rfl | rfl | rfl
  · exact zero_pow (by obtain ⟨k,rfl⟩ := odd; omega)
  · exact one_pow e
  · exact odd.neg_one_pow

def signedExponent (D : ℕ) := 2*D+1

theorem signed_exponent (D : ℕ) : D<signedExponent D ∧ Odd (signedExponent D) := by
  constructor
  · unfold signedExponent; omega
  · exact ⟨D,rfl⟩

theorem signed_original (D : ℕ) (p : Program (Node (Leaves m R)) n) :
    (generalTransform (signedExponent D) p).state.size ≤ n+m*(2*(signedExponent D).size) ∧
    (∀ x : Fin m → R, (∀j,x j=0 ∨ x j=1 ∨ x j= -1) →
      (fun i => (generalTransform (signedExponent D) p).state.body.run
        (Node.value (Sum.elim x id)) ((generalTransform (signedExponent D) p).keep i)) =
        p.run (Node.value (Sum.elim x id))) ∧
    ∀ i k, 0<k → k≤D → homogeneousComponent k
      (polynomial (generalTransform (signedExponent D) p).state.body
        ((generalTransform (signedExponent D) p).keep i))=0 := by
  refine ⟨general_size _ p,?_,fun i k hk hd => general_killed _ D (signed_exponent D).1 p i k hk hd⟩
  intro x hx
  exact fixed_registers _ p x (fun j => signed_fixed _ (signed_exponent D).2 _ (hx j))

end Paper7.GlobalPower

namespace Paper7.GlobalPower
variable {K : Type} [Field K] [Fintype K]

theorem field_fixed (k : ℕ) (x : K) : x^(1+(Fintype.card K-1)*k)=x := by
  by_cases h : x=0
  · subst x
    rw [zero_pow (by omega)]
  · rw [pow_add,pow_one,pow_mul,FiniteField.pow_card_sub_one_eq_one x h,one_pow,mul_one]

def fieldExponent (K : Type) [Fintype K] (D : ℕ) := 1+(Fintype.card K-1)*(D+1)

theorem field_exponent (D : ℕ) :
    D<fieldExponent K D ∧ Nat.ModEq (Fintype.card K-1) (fieldExponent K D) 1 := by
  have hcard : 2≤Fintype.card K := Fintype.one_lt_card
  constructor
  · have bound := Nat.mul_le_mul_right (D+1) (show 1≤Fintype.card K-1 by omega)
    unfold fieldExponent
    omega
  · change (1+(Fintype.card K-1)*(D+1))%(Fintype.card K-1)=1%(Fintype.card K-1)
    simp [Nat.add_mod]

theorem finite_field_original {m n : ℕ} (D : ℕ)
    (p : SharedCircuit.Program (BalancedFactors.Node (Leaves m K)) n) :
    (generalTransform (fieldExponent K D) p).state.size ≤ n+m*(2*(fieldExponent K D).size) ∧
    (∀ x : Fin m → K,
      (fun i => (generalTransform (fieldExponent K D) p).state.body.run
        (BalancedFactors.Node.value (Sum.elim x id)) ((generalTransform (fieldExponent K D) p).keep i)) =
        p.run (BalancedFactors.Node.value (Sum.elim x id))) ∧
    ∀ i k, 0<k → k≤D → MvPolynomial.homogeneousComponent k
      (polynomial (generalTransform (fieldExponent K D) p).state.body
        ((generalTransform (fieldExponent K D) p).keep i))=0 := by
  refine ⟨general_size _ p,?_,fun i k hk hd => general_killed _ D (field_exponent D).1 p i k hk hd⟩
  intro x
  exact fixed_registers _ p x (fun j => field_fixed (D+1) (x j))

#print axioms boolean_observation
#print axioms signed_original
#print axioms finite_field_original
end Paper7.GlobalPower
