import Paper7.FeatureTables
import Paper7.FeatureIdentities

namespace Paper7.FeatureGateCircuit

open TreeDescent FeatureMoments FeatureTables FiniteArithmetic
open scoped BigOperators

variable {B I R : Type} [DecidableEq B] [CommSemiring R] {d : ℕ}

noncomputable def affineExpr (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice (C∩Sa) → I) (right : Fin d → Choice (C∩Sb) → I)
    (c : R) (A D : Fin d → R) (a : Choice C) : Expr R I :=
  .binary .add
    (.binary .add
      (.binary .mul (taus pins ((Sa∪Sb)\C)) (.atom (.inr c)))
      (finiteSum fun k => .binary .mul (.atom (.inr (A k)))
        (.binary .mul (taus pins ((Sa∪Sb)\(C∪Sa)))
          (.atom (.inl (left k (restrict (C∩Sa) (context C a))))))))
    (finiteSum fun k => .binary .mul (.atom (.inr (D k)))
      (.binary .mul (taus pins ((Sa∪Sb)\(C∪Sb)))
        (.atom (.inl (right k (restrict (C∩Sb) (context C a)))))))

theorem affineExpr_value (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice (C∩Sa) → I) (right : Fin d → Choice (C∩Sb) → I)
    (c : R) (A D : Fin d → R) (a : Choice C) (x : I → R)
    (f g : Fin d → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j))
    (hL : ∀ j b, x (left j b)=marginal (x ∘ pins) Sa (C∩Sa) (f j) (context (C∩Sa) b))
    (hR : ∀ j b, x (right j b)=marginal (x ∘ pins) Sb (C∩Sb) (g j) (context (C∩Sb) b)) :
    exprValue x (affineExpr pins Sa Sb C left right c A D a)=
      marginal (x ∘ pins) (Sa∪Sb) C (fun z => c+(∑ j, A j*f j z)+∑ j, D j*g j z)
        (context C a) := by
  simp only [affineExpr,exprValue,operation,Sum.elim_inr,Sum.elim_inl,id_eq,
    finiteSum_value,taus_value,hL,hR]
  simp_rw [restrict_value _ _ (marginal_depends (x ∘ pins) Sa (C∩Sa) _ (hf _)),
    restrict_value _ _ (marginal_depends (x ∘ pins) Sb (C∩Sb) _ (hg _))]
  exact (congrFun (marginal_affine (x ∘ pins) Sa Sb C c A D f g hf hg) (context C a)).symm

theorem affineExpr_cost (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice (C∩Sa) → I) (right : Fin d → Choice (C∩Sb) → I)
    (c : R) (A D : Fin d → R) (a : Choice C) (r : ℕ) (hr : (Sa∪Sb).card≤r) :
    (affineExpr pins Sa Sb C left right c A D a).ops≤(2*d+1)*(2*r+3) := by
  simp only [affineExpr,Expr.ops,taus_ops,finiteSum_ops,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,zero_add,add_zero]
  have h0 := (Finset.card_le_card (Finset.sdiff_subset : (Sa∪Sb)\C⊆Sa∪Sb)).trans hr
  have h1 := (Finset.card_le_card (Finset.sdiff_subset : (Sa∪Sb)\(C∪Sa)⊆Sa∪Sb)).trans hr
  have h2 := (Finset.card_le_card (Finset.sdiff_subset : (Sa∪Sb)\(C∪Sb)⊆Sa∪Sb)).trans hr
  nlinarith

noncomputable def bilinearExpr (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (T : Fin d → Fin d → R) (a : Choice C) : Expr R I :=
  finiteSum (fun b : Choice ((Sa∩Sb)\C) =>
    let z := replace ((Sa∩Sb)\C) b.val (context C a)
    .binary .mul (marks pins ((Sa∩Sb)\C) b.val)
      (finiteSum (fun k => finiteSum (fun l =>
        .binary .mul (.atom (.inr (T k l)))
          (.binary .mul
            (.atom (.inl (left k (restrict ((C∩Sa)∪(Sa∩Sb)) z))))
            (.atom (.inl (right l (restrict ((C∩Sb)∪(Sa∩Sb)) z)))))))))

theorem bilinearExpr_value (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (T : Fin d → Fin d → R) (a : Choice C) (x : I → R)
    (f g : Fin d → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j))
    (hL : ∀ j b, x (left j b)=marginal (x ∘ pins) Sa ((C∩Sa)∪(Sa∩Sb)) (f j)
      (context ((C∩Sa)∪(Sa∩Sb)) b))
    (hR : ∀ j b, x (right j b)=marginal (x ∘ pins) Sb ((C∩Sb)∪(Sa∩Sb)) (g j)
      (context ((C∩Sb)∪(Sa∩Sb)) b)) :
    exprValue x (bilinearExpr pins Sa Sb C left right T a)=
      marginal (x ∘ pins) (Sa∪Sb) C (fun z => ∑ j, ∑ k, T j k*(f j z*g k z))
        (context C a) := by
  simp only [bilinearExpr,finiteSum_value,exprValue,operation,Sum.elim_inr,Sum.elim_inl,
    id_eq,marks_value,hL,hR]
  simp_rw [restrict_value _ _ (marginal_depends (x ∘ pins) Sa ((C∩Sa)∪(Sa∩Sb)) _ (hf _)),
    restrict_value _ _ (marginal_depends (x ∘ pins) Sb ((C∩Sb)∪(Sa∩Sb)) _ (hg _))]
  rw [sum_choice ((Sa∩Sb)\C) (fun b => weight (x ∘ pins) ((Sa∩Sb)\C) b*
    (∑ j, ∑ k, T j k*(
      marginal (x ∘ pins) Sa ((C∩Sa)∪(Sa∩Sb)) (f j)
        (replace ((Sa∩Sb)\C) b (context C a))*
      marginal (x ∘ pins) Sb ((C∩Sb)∪(Sa∩Sb)) (g k)
        (replace ((Sa∩Sb)\C) b (context C a)))))]
  exact (congrFun (marginal_bilinear (x ∘ pins) Sa Sb C T f g hf hg) (context C a)).symm

theorem bilinearExpr_cost (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (T : Fin d → Fin d → R) (a : Choice C) :
    (bilinearExpr pins Sa Sb C left right T a).ops=
      2^((Sa∩Sb)\C).card*(((Sa∩Sb)\C).card+3*d^2+d+2) := by
  simp only [bilinearExpr,finiteSum_ops,Expr.ops,marks_ops,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,choice_card,smul_eq_mul,zero_add,add_zero]
  ring

#print axioms affineExpr_value
#print axioms affineExpr_cost
#print axioms bilinearExpr_value
#print axioms bilinearExpr_cost

end Paper7.FeatureGateCircuit
