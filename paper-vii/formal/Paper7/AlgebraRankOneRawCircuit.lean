import Paper7.AlgebraRankOnePrimitivePair

/-! The two formal polynomials of the dense E3 example are simultaneous
outputs of the original charged circuit over the scalar ring. -/

noncomputable section
namespace Paper7.ProductContraction.RawPrimitive
open MvPolynomial FiniteArithmetic TreeDescent
open scoped BigOperators Classical

variable {E L U V A I R S : Type} [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [CommSemiring R] [CommSemiring S]

omit [DecidableEq E] in
theorem side_positive (k : E → V) (v : V) (branch : 1 < Fintype.card (Ports k v)) :
    0 < sideLoss k := by
  have h : Fintype.card (Ports k v) - 1 ≤ sideLoss k :=
    Finset.single_le_sum (f := fun w => Fintype.card (Ports k w) - 1)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

omit [DecidableEq E] in
theorem degree_positive (l : E → L) (u : E → U)
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v))
    (branch : (∃ v, 1 < Fintype.card (Ports l v)) ∨ (∃ v, 1 < Fintype.card (Ports u v))) :
    0 < degree_ E L U := by
  have hL := loss_count l hl
  have hU := loss_count u hu
  unfold degree_
  rcases branch with ⟨v, h⟩ | ⟨v, h⟩
  · have := side_positive l v h; omega
  · have := side_positive u v h; omega

omit [Fintype V] in
private theorem feature_map (φ : R →+* S) (k : E → V) (put : Raw k A → I) (o : Features k A) :
    exprMap φ (featureExpr k put o) = featureExpr k put o := by
  rcases o with v | ⟨v, i, a⟩ <;> simp [featureExpr, finiteSum_map, exprMap, wireMap]

omit [Fintype A] [DecidableEq E] [DecidableEq A] in
private theorem power_map (φ : R →+* S) (k : E → V) (put : Features k A → I) :
    exprMap φ (sidePower k put) = sidePower k put := by
  simp [sidePower, finiteProd_map, exprMap, wireMap]

private theorem pair_map (φ : R →+* S) (l : E → L) (u : E → U) :
    circuitMap φ (pairCircuit (A := A) l u) = pairCircuit l u := by
  simp only [pairCircuit, circuitMap, collect_map, feature_map, exprMap_compile,
    edgeExpression, denExpression, finiteProd_map, finiteSum_map, exprMap, power_map, wireMap]
  congr 3
  funext b
  cases b <;> rfl

theorem charged (l : E → L) (u : E → U)
    (hl : ∀ v, 0 < Fintype.card (Ports l v)) (hu : ∀ v, 0 < Fintype.card (Ports u v)) :
    let Q := pairCircuit (R := R) (A := A) l u
    Q.gates = sideWork l A + sideWork u A + (2 * Fintype.card A + 3) * Fintype.card E + 1 ∧
    evaluate (circuitMap (C : R →+* MvPolynomial (RawPair l u A) R) Q) X =
      (fun b => if b then den l u else num l u) := by
  refine ⟨pairCircuit_cost l u hl hu, ?_⟩
  dsimp only
  rw [pair_map]
  convert pairCircuit_correct l u (entries l Sum.inl) (entries u Sum.inr) using 1
  congr 1
  funext z
  cases z <;> rfl

end Paper7.ProductContraction.RawPrimitive

#print axioms Paper7.ProductContraction.RawPrimitive.charged
#print axioms Paper7.ProductContraction.RawPrimitive.degree_positive
