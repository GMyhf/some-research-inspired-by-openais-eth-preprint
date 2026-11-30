import Paper7.FeatureRoutedCost

namespace Paper7.FeatureRoutedCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic FeatureProgram FeatureContexts
open scoped BigOperators

variable {B R S : Type} [DecidableEq B] [CommSemiring R] [CommSemiring S] {d : ℕ}

def mapGateData (φ : R →+* S) {n : ℕ} (g : FeatureProgram.Gate B R d n)
    (h : GateData g) : GateData (g.map φ) :=
  match g,h with
  | .constant _,_ => ()
  | .input _ _,_ => ()
  | .affine _ _ _ _ _,_ => ()
  | .bilinear _ _ T,h => ⟨h.val,by
      intro j k l
      change φ (T j k l)=_
      rw [h.property]
      split_ifs <;> simp⟩

def mapData (φ : R →+* S) : {n : ℕ} → (p : Program (FeatureProgram.Gate B R d) n) →
    Data p → Data (FeatureProgram.map φ p)
  | _, .empty, _ => ()
  | _, .push p g, h => ⟨mapData φ p h.1,mapGateData φ g h.2⟩

theorem node_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B) :
    circuitMap φ (node p g h C)=
      node (FeatureProgram.map φ p) (g.map φ) (mapGateData φ g h) C := by
  cases g <;> simp only [node,mapGateData,FeatureProgram.Gate.map,
    FeatureCompilerMap.node_map,FeatureRouting.node_map,erase_map]

theorem extend_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B) :
    circuitMap φ (extend p g h C)=
      extend (FeatureProgram.map φ p) (g.map φ) (mapGateData φ g h) C := by
  simp only [extend,circuitMap,node_map,wireMap,Sum.map_inl,id_eq]
  congr 1
  apply congrArg Circuit.wiring
  funext z
  cases z with
  | inl b => rfl
  | inr z =>
    rcases z with ⟨a,t⟩
    refine Fin.cases ?_ (fun k => ?_) a t
    · intro t; rfl
    · intro t; rfl

theorem compile_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (h : Data p) (C : Fin n → Finset B) :
    circuitMap φ (compile p h C)=compile (FeatureProgram.map φ p) (mapData φ p h) C := by
  induction p with
  | empty =>
    simp only [compile,FeatureProgram.map,circuitMap]
    congr 1
    funext z
    cases z with
    | inl b => rfl
    | inr z => exact z.1.elim0
  | push p g ih => simp only [compile,FeatureProgram.map,mapData,circuitMap,ih,extend_map]

variable [Fintype B]

theorem weighted_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (h : Data p) (out : Fin n) (j : Fin d) :
    circuitMap φ (weighted p h out j)=weighted (FeatureProgram.map φ p) (mapData φ p h) out j := by
  simp only [weighted,circuitMap,compile_map,exprMap_compile,FeatureCompilerMap.finishExpr_map]
  rw [FeatureProgram.erase_map]

theorem formal_weighted {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (h : Data p) (out : Fin n) (j : Fin d) :
    evaluate (circuitMap (MvPolynomial.C : R →+* MvPolynomial (B × Bool) R) (weighted p h out j))
        MvPolynomial.X ()=
      ∑ x : B → Bool, (∏ i, MvPolynomial.X (i,x i))*MvPolynomial.C (values p x out j) := by
  rw [weighted_map,weighted_correct]
  simp_rw [values_map]

#print axioms compile_map
#print axioms weighted_map
#print axioms formal_weighted

end Paper7.FeatureRoutedCompiler
