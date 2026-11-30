import Paper7.FeatureOutput
import Paper7.FeatureProgramMap
import Paper7.FiniteArithmeticMap

namespace Paper7.FeatureCompilerMap

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic
open FeatureProgram FeatureContexts FeatureCompiler FeatureGateCircuit FeatureNodeCircuit
open scoped BigOperators

variable {B I R S : Type} [DecidableEq B] [CommSemiring R] [CommSemiring S] {d : ℕ}

theorem marks_map (φ : R →+* S) (pins : B × Bool → I) (C a : Finset B) :
    exprMap φ (marks pins C a)=marks pins C a := by
  rw [marks,finiteProd_map]
  rfl

omit [DecidableEq B] in
theorem taus_map (φ : R →+* S) (pins : B × Bool → I) (C : Finset B) :
    exprMap φ (taus pins C)=taus pins C := by
  rw [taus,finiteProd_map]
  rfl

theorem edgeExpr_map (φ : R →+* S) (pins : B × Bool → I) (C E : Finset B)
    (old : Choice C → I) (a : Choice E) :
    exprMap φ (edgeExpr pins C E old a)=edgeExpr pins C E old a := by
  simp only [edgeExpr,finiteSum_map,exprMap,marks_map,wireMap,Sum.map_inl,id_eq]

theorem edgeCircuit_map (φ : R →+* S) (pins : B × Bool → I) (C E : Finset B)
    (old : Fin d → Choice C → I) :
    circuitMap φ (edgeCircuit pins C E old)=edgeCircuit pins C E old := by
  simp only [edgeCircuit,collect_map,edgeExpr_map]

theorem affineExpr_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice (C∩Sa) → I) (right : Fin d → Choice (C∩Sb) → I)
    (c : R) (A D : Fin d → R) (a : Choice C) :
    exprMap φ (affineExpr pins Sa Sb C left right c A D a)=
      affineExpr pins Sa Sb C left right (φ c) (φ ∘ A) (φ ∘ D) a := by
  simp only [affineExpr,exprMap,finiteSum_map,taus_map,wireMap,Sum.map_inl,Sum.map_inr,id_eq,
    Function.comp_apply]

theorem bilinearExpr_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (T : Fin d → Fin d → R) (a : Choice C) :
    exprMap φ (bilinearExpr pins Sa Sb C left right T a)=
      bilinearExpr pins Sa Sb C left right (fun j k => φ (T j k)) a := by
  simp only [bilinearExpr,finiteSum_map,exprMap,marks_map,wireMap,Sum.map_inl,Sum.map_inr,id_eq]

theorem edges_map (φ : R →+* S) (pins : B × Bool → I) (Ca Cb Ea Eb : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I) :
    circuitMap φ (edges pins Ca Cb Ea Eb left right)=edges pins Ca Cb Ea Eb left right := by
  simp only [edges,circuitMap,edgeCircuit_map,wireMap,Sum.map_inl,id_eq]

theorem affine_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (c : Fin d → R) (A D : Fin d → Fin d → R) :
    circuitMap φ (affine pins Sa Sb Ca Cb C left right c A D)=
      affine pins Sa Sb Ca Cb C left right (φ ∘ c) (fun j k => φ (A j k)) (fun j k => φ (D j k)) := by
  simp only [affine,circuitMap,edges_map,collect_map,affineExpr_map,Function.comp_def]

theorem bilinear_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (T : Fin d → Fin d → Fin d → R) :
    circuitMap φ (bilinear pins Sa Sb Ca Cb C left right T)=
      bilinear pins Sa Sb Ca Cb C left right (fun j k l => φ (T j k l)) := by
  simp only [bilinear,circuitMap,edges_map,collect_map,bilinearExpr_map]

theorem inputExpr_map (φ : R →+* S) (pins : B × Bool → I) (i : B) (C : Finset B)
    (v : Bool → R) (a : Choice C) :
    exprMap φ (inputExpr pins i C v a)=inputExpr pins i C (φ ∘ v) a := by
  by_cases hi : i∈C <;> simp [inputExpr,hi,exprMap,wireMap]

theorem node_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B) :
    circuitMap φ (node p g C)=node (FeatureProgram.map φ p) (g.map φ) C := by
  cases g <;>
    simp only [node,FeatureProgram.Gate.map,erase_map,collect_map,exprMap,wireMap,
      Sum.map_inr,inputExpr_map,affine_map,bilinear_map,Function.comp_def]

theorem extend_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B) :
    circuitMap φ (extend p g C)=extend (FeatureProgram.map φ p) (g.map φ) C := by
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
    (C : Fin n → Finset B) :
    circuitMap φ (compile p C)=compile (FeatureProgram.map φ p) C := by
  induction p with
  | empty =>
    simp only [FeatureCompiler.compile,FeatureProgram.map,circuitMap]
    congr 1
    funext z
    cases z with
    | inl b => rfl
    | inr z => exact z.1.elim0
  | push p g ih => simp only [FeatureCompiler.compile,FeatureProgram.map,circuitMap,ih,extend_map]

variable [Fintype B]

theorem finishExpr_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (out : Fin n) (j : Fin d) :
    exprMap φ (finishExpr p C out j)=finishExpr (FeatureProgram.map φ p) C out j := by
  simp only [finishExpr,exprMap,taus_map,edgeExpr_map,erase_map]

theorem weighted_map (φ : R →+* S) {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (out : Fin n) (j : Fin d) :
    circuitMap φ (weighted p out j)=weighted (FeatureProgram.map φ p) out j := by
  simp only [weighted,circuitMap,compile_map,exprMap_compile,finishExpr_map]
  rw [FeatureProgram.erase_map]

theorem formal_weighted {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (out : Fin n) (j : Fin d) :
    evaluate (circuitMap (MvPolynomial.C : R →+* MvPolynomial (B × Bool) R) (weighted p out j))
        MvPolynomial.X ()=
      ∑ x : B → Bool, (∏ i, MvPolynomial.X (i,x i))*MvPolynomial.C (values p x out j) := by
  rw [weighted_map,weighted_correct]
  simp_rw [values_map]

#print axioms compile_map
#print axioms weighted_map
#print axioms formal_weighted

end Paper7.FeatureCompilerMap
