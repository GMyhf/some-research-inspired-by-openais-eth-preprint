import Paper7.FinitePrecisionFractional
import Paper7.DivisionElimination
import Paper7.AlgebraIntegerSeparator

/-! A rational circuit computing a polynomial of degree at most d has a
division-free circuit of linear-plus-logarithmic size for its top component.
The shadow may have terms of all lower degrees. -/

noncomputable section
namespace Paper7.RadixGrid.FractionalTop
open MvPolynomial DegreeComponent SharedCircuit NativeTopology BalancedFactors
open scoped BigOperators Classical

variable {m n : ℕ} {K : Type} [Field K]

theorem top (a : Fin m → K) (P : MvPolynomial (Fin m) K) (d : ℕ)
    (bound : P.totalDegree ≤ d) : (affine a P).coeff d = homogeneousComponent d P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum, Polynomial.finset_sum_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases eq : s.degree = d
  · subst d
    rw [affine_monomial_top, homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl), if_pos rfl]
  · have ord : s.degree = order s := Finsupp.degree_eq_sum s
    have sd : s.degree < d := lt_of_le_of_ne (ord.trans_le ((order_le_degree hs).trans bound)) eq
    have low : (monomial s (coeff s P)).totalDegree < d := (totalDegree_monomial_le ..).trans_lt sd
    rw [← scale_translate, scale_coefficient, homogeneousComponent_eq_zero _ _
      ((translate_degree a _).trans_lt low), homogeneousComponent_eq_zero _ _ low]

theorem geometric (N V P : MvPolynomial (Fin m) K) (a : Fin m → K) (d : ℕ)
    (degree : P.totalDegree ≤ d) (formal : N = P*V) (legal : eval a V ≠ 0) :
    let c := (eval a V)⁻¹
    let r := 1 - C c * translate a V
    homogeneousComponent d (C c * translate a N * ∑ j ∈ Finset.range (d+1), r^j) =
      homogeneousComponent d P := by
  dsimp only
  let r := 1 - C (eval a V)⁻¹ * translate a V
  have hr : (scale r).coeff 0 = 0 := by
    simp only [r,map_sub,map_one,map_mul,scale_translate]
    rw [Polynomial.coeff_sub,Polynomial.mul_coeff_zero,affine_constant]
    simp only [scale,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_zero,Polynomial.coeff_one_zero]
    rw [←map_mul,inv_mul_cancel₀ legal,map_one,sub_self]
  have eq : C (eval a V)⁻¹ * translate a N * ∑ j ∈ Finset.range (d+1), r^j =
      translate a P * (1-r^(d+1)) := by
    rw [←geometric_identity r (d+1),formal,map_mul]
    dsimp [r]
    ring
  rw [←scale_coefficient,eq,map_mul,map_sub,map_one,map_pow,truncated_product _ _ hr,scale_translate]
  exact top a P d degree

private def node {n : ℕ} : ArithGate (Fin m) K n → Node (Bare m K) n
  | .input i => ⟨.add,.leaf (.inl i),.leaf (.inr 0)⟩
  | .constant c => ⟨.add,.leaf (.inr c),.leaf (.inr 0)⟩
  | .add i j => ⟨.add,.gate i,.gate j⟩
  | .sub i j => ⟨.sub,.gate i,.gate j⟩
  | .mul i j => ⟨.mul,.gate i,.gate j⟩
  | .oneMinus i => ⟨.sub,.leaf (.inr 1),.gate i⟩

private def binary : {n : ℕ} → Program (ArithGate (Fin m) K) n → Program (Node (Bare m K)) n
  | _,.empty => .empty
  | _,.push p g => .push (binary p) (node g)

private theorem binary_value (p : Program (ArithGate (Fin m) K) n) (i : Fin n) :
    bareOutput (binary p) (.gate i) = p.formal.values X i := by
  induction p with
  | empty => exact Fin.elim0 i
  | @push n p g ih =>
    cases i using Fin.cases with
    | succ i => exact ih i
    | zero =>
      have old : (binary p).run (Node.value (Sum.elim X C)) = p.formal.values X := funext ih
      change (node g).value (Sum.elim X C) _ = ArithGate.interpret X (g.mapConstants C) _
      rw [old]
      cases g <;> simp [node,Node.value,Ref.value,Binary.value,ArithGate.interpret,ArithGate.mapConstants,Program.formal,Program.values]

theorem bounded_trace (t : RationalCircuit.Trace (Fin m) K) (P : MvPolynomial (Fin m) K)
    (d : ℕ) (degree : P.totalDegree ≤ d) (formal : t.num = P*t.den)
    (a : Fin m → K) (z : K) (legal : t.run a = some z) :
    ∃ (n : ℕ) (_ : n ≤ 12*t.length+10+5*(d+1).size)
      (B : Program (Node (Bare m K)) n) (o : Ref (Bare m K) n),
      homogeneousComponent d (bareOutput B o) = homogeneousComponent d P := by
  let f := RationalCircuit.compile t.program
  let Q := DivisionElimination.componentCircuit a f.body (f.numerator t.output)
    (f.denominator t.output) (eval a t.den)⁻¹ d
  have size := DivisionElimination.component_cost a f.body (f.numerator t.output)
    (f.denominator t.output) (eval a t.den)⁻¹ d
  have price := RationalCircuit.cleared_cost t.program
  refine ⟨Q.length, ?_, binary Q.body, .gate Q.port, ?_⟩
  · dsimp only [Q, f] at *; omega
  · rw [binary_value, DivisionElimination.component_polynomial]
    exact geometric t.num t.den P a d degree formal (t.run_polynomials a z legal).1

end Paper7.RadixGrid.FractionalTop

#print axioms Paper7.RadixGrid.FractionalTop.bounded_trace
