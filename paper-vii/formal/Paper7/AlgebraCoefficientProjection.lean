import Paper7.AlgebraBalancedProgram

/-! Reconstruct an entire homogeneous component in its finite coefficient
space. An affine variable substitution after degree extraction induces a
literal linear coordinate change on every fixed output-degree space. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {G H K : Type} [Finite G] [Field K]

instance finiteExponents (G : Type) [Finite G] (d : ℕ) : Finite (Exponents G d) :=
  Set.Finite.to_subtype ((Finsupp.finite_of_degree_le (σ:=G) d).subset (fun _ h => Eq.le h))

noncomputable def fromCoefficients (d : ℕ) (t : Exponents G d → K) : Poly G K := by
  classical
  letI := Fintype.ofFinite (Exponents G d)
  exact ∑ m,monomial m.val (t m)

/-- Recover precisely the requested total-degree component, even for a
polynomial with terms of unboundedly higher degree relative to the circuit. -/
theorem recover_component (d : ℕ) (P : Poly G K) :
    fromCoefficients d (coefficients d P)=homogeneousComponent d P := by
  classical
  letI := Fintype.ofFinite (Exponents G d)
  ext m
  simp only [fromCoefficients,coeff_sum,coeff_monomial,coefficients,coeff_homogeneousComponent]
  by_cases hm : m.degree=d
  · rw [if_pos hm,Finset.sum_eq_single (⟨m,hm⟩ : Exponents G d)]
    · simp
    · intro i _ hi
      exact if_neg (fun he => hi (Subtype.ext he))
    · simp
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro he
    exact hm (he ▸ i.2)

noncomputable def transfer (s : G → Poly H K) (d k : ℕ) (t : Exponents G d → K) : Exponents H k → K :=
  coefficients k (eval₂Hom C s (fromCoefficients d t))

private noncomputable def pullCoordinate (s : G → Poly H K) (d k : ℕ) (j : Exponents H k) :
    Poly (Exponents G d) K := by
  classical
  letI := Fintype.ofFinite (Exponents G d)
  exact ∑ i,C (coeff j.val (eval₂Hom C s (monomial i.val (1:K))))*X i

private theorem transfer_eval (s : G → Poly H K) (d k : ℕ) (t : Exponents G d → K) (j : Exponents H k) :
    eval t (pullCoordinate s d k j)=transfer s d k t j := by
  classical
  letI := Fintype.ofFinite (Exponents G d)
  simp only [pullCoordinate,transfer,coefficients,fromCoefficients,map_sum,map_mul,eval_C,eval_X,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←show C (t i)*monomial i.val (1:K)=monomial i.val (t i) by rw [C_mul_monomial,mul_one],
    map_mul,eval₂Hom_C,coeff_C_mul,mul_comm]

/-- Polynomial preimages of tests certify continuity of the full linear map.
No individual approximating circuit or summand is assigned a limit. -/
theorem border_transfer (s : G → Poly H K) (d k : ℕ) (A : Set (Exponents G d → K))
    (B : Set (Exponents H k → K)) (t : Exponents G d → K) (maps : ∀x∈A,transfer s d k x∈B)
    (ht : Border A t) : Border B (transfer s d k t) := by
  have ev (x : Exponents G d → K) (f : Poly (Exponents H k) K) :
      eval x (eval₂Hom C (pullCoordinate s d k) f)=eval (transfer s d k x) f := by
    change eval x (eval₂ C (pullCoordinate s d k) f)=_
    rw [eval_eval₂]
    have hh : (eval x).comp C=RingHom.id K := by ext a; simp
    rw [hh,show (fun j => eval x (pullCoordinate s d k j))=transfer s d k x from funext (transfer_eval s d k x)]
    rfl
  intro f hf
  rw [←ev t]
  exact ht _ fun x hx => (ev x f).trans (hf _ (maps x hx))

#print axioms recover_component
#print axioms border_transfer

end Paper7.BalancedFactors
