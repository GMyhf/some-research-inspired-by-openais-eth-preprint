import Paper7.FeatureCompilerMap
import Mathlib.Logic.Equiv.Sum

namespace Paper7.FeatureRouting

open TreeDescent FeatureMoments FeatureTables FiniteArithmetic FeatureGateCircuit FeatureNodeCircuit
open scoped BigOperators

variable {B I R S : Type} [DecidableEq B] [CommSemiring R] {d : ℕ}

abbrev Fiber (route : Fin d × Fin d → Fin d) (j : Fin d) := {p : Fin d × Fin d // route p=j}
abbrev Terms (d : ℕ) (C O : Finset B) := Choice C × (Choice (O\C) × (Fin d × Fin d))

theorem sum_fiber (route : Fin d × Fin d → Fin d) (j : Fin d) (f : Fin d × Fin d → R) :
    (∑ p : Fiber route j, f p.val)=∑ p : Fin d × Fin d, if route p=j then f p else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem fiber_card_sum (route : Fin d × Fin d → Fin d) :
    (∑ j, Fintype.card (Fiber route j))=d^2 := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv route)
  simpa [Fiber,Fintype.card_prod,pow_two] using h

noncomputable def termExpr (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (t : Terms d C (Sa∩Sb)) : Expr R I :=
  let z := replace ((Sa∩Sb)\C) t.2.1.val (context C t.1)
  .binary .mul (marks pins ((Sa∩Sb)\C) t.2.1.val)
    (.binary .mul (.atom (.inl (left t.2.2.1 (restrict ((C∩Sa)∪(Sa∩Sb)) z))))
      (.atom (.inl (right t.2.2.2 (restrict ((C∩Sb)∪(Sa∩Sb)) z)))))

noncomputable def gather (route : Fin d × Fin d → Fin d) (C O : Finset B)
    (j : Fin d) (a : Choice C) : Expr R (Terms d C O) :=
  finiteSum (fun z : Choice (O\C) × Fiber route j => .atom (.inl (a,z.1,z.2.val)))

noncomputable def parent (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (route : Fin d × Fin d → Fin d) : Circuit R I (Fin d × Choice C) :=
  .seq (collect (termExpr pins Sa Sb C left right))
    (collect (fun z => gather route C (Sa∩Sb) z.1 z.2))

theorem parent_value (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (route : Fin d × Fin d → Fin d) (x : I → R) (j : Fin d) (a : Choice C) :
    evaluate (parent pins Sa Sb C left right route) x (j,a)=
      exprValue x (bilinearExpr pins Sa Sb C left right (fun k l => if route (k,l)=j then 1 else 0) a) := by
  simp only [parent,evaluate,collect_value,gather,finiteSum_value,Fintype.sum_prod_type,
    exprValue,Sum.elim_inl,Sum.elim_inr,id_eq,termExpr,operation,marks_value,bilinearExpr]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_fiber route j (fun kl => weight (x ∘ pins) ((Sa∩Sb)\C) b.val*
    (x (left kl.1 (restrict ((C∩Sa)∪(Sa∩Sb))
      (replace ((Sa∩Sb)\C) b.val (context C a))))*
     x (right kl.2 (restrict ((C∩Sb)∪(Sa∩Sb))
      (replace ((Sa∩Sb)\C) b.val (context C a))))))]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp

theorem parent_cost (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (route : Fin d × Fin d → Fin d) :
    (parent (R:=R) pins Sa Sb C left right route).gates=
      d^2*2^(C∪(Sa∩Sb)).card*(((Sa∩Sb)\C).card+3) := by
  have hp : 2^C.card*2^((Sa∩Sb)\C).card=2^(C∪(Sa∩Sb)).card := by
    rw [← pow_add]
    congr 1
    have h := Finset.card_sdiff_add_card (Sa∩Sb) C
    rw [Finset.union_comm] at h
    omega
  simp only [parent,Circuit.gates,collect_ops,termExpr,Expr.ops,marks_ops,gather,finiteSum_ops,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,choice_card,Terms,
    zero_add,add_zero,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,choice_card,smul_eq_mul,mul_zero,zero_add]
  rw [← Finset.mul_sum,← Finset.mul_sum,fiber_card_sum]
  calc
    _=d^2*(2^C.card*2^((Sa∩Sb)\C).card)*(((Sa∩Sb)\C).card+3) := by ring
    _=_ := by rw [hp]

noncomputable def node (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (route : Fin d × Fin d → Fin d) : Circuit R I (Fin d × Choice C) :=
  let Ea := (C∩Sa)∪(Sa∩Sb)
  let Eb := (C∩Sb)∪(Sa∩Sb)
  .seq (edges pins Ca Cb Ea Eb left right)
    (parent (pairPins pins Ea Eb) Sa Sb C (pairLeft Ea Eb) (pairRight Ea Eb) route)

theorem node_value (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hCa : Ca⊆Sa) (hCb : Cb⊆Sb) (hEa : (C∩Sa)∪(Sa∩Sb)⊆Ca) (hEb : (C∩Sb)∪(Sa∩Sb)⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (route : Fin d × Fin d → Fin d) (x : I → R)
    (f g : Fin d → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j))
    (hL : ∀ j a, x (left j a)=marginal (x ∘ pins) Sa Ca (f j) (context Ca a))
    (hR : ∀ j a, x (right j a)=marginal (x ∘ pins) Sb Cb (g j) (context Cb a))
    (j : Fin d) (a : Choice C) :
    evaluate (node pins Sa Sb Ca Cb C left right route) x (j,a)=
      marginal (x ∘ pins) (Sa∪Sb) C
        (fun z => ∑ k, ∑ l, (if route (k,l)=j then 1 else 0)*(f k z*g l z)) (context C a) := by
  change evaluate (parent _ _ _ _ _ _ route) (evaluate (edges pins Ca Cb _ _ left right) x) (j,a)=_
  rw [parent_value]
  apply bilinearExpr_value _ Sa Sb C _ _ _ a _ f g hf hg
  · intro k b
    exact edgeCircuit_value pins Sa Ca _ hCa hEa left x f hf hL k b
  · intro k b
    exact edgeCircuit_value pins Sb Cb _ hCb hEb right x g hg hR k b

theorem node_cost (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hEa : (C∩Sa)∪(Sa∩Sb)⊆Ca) (hEb : (C∩Sb)∪(Sa∩Sb)⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (route : Fin d × Fin d → Fin d) :
    (node (R:=R) pins Sa Sb Ca Cb C left right route).gates≤
      d*2^Ca.card*(Ca.card+2)+d*2^Cb.card*(Cb.card+2)+
        d^2*2^(C∪(Sa∩Sb)).card*(((Sa∩Sb)\C).card+3) := by
  simp only [node,edges,Circuit.gates,zero_add,parent_cost]
  exact Nat.add_le_add_right
    (Nat.add_le_add (edgeCircuit_cost _ _ _ hEa left) (edgeCircuit_cost _ _ _ hEb right)) _

variable [CommSemiring S]

theorem parent_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb C : Finset B)
    (left : Fin d → Choice ((C∩Sa)∪(Sa∩Sb)) → I)
    (right : Fin d → Choice ((C∩Sb)∪(Sa∩Sb)) → I)
    (route : Fin d × Fin d → Fin d) :
    circuitMap φ (parent pins Sa Sb C left right route)=parent pins Sa Sb C left right route := by
  simp only [parent,circuitMap,collect_map,termExpr,gather,exprMap,finiteSum_map,
    FeatureCompilerMap.marks_map,wireMap,Sum.map_inl,id_eq]
  rfl

theorem node_map (φ : R →+* S) (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (route : Fin d × Fin d → Fin d) :
    circuitMap φ (node pins Sa Sb Ca Cb C left right route)=node pins Sa Sb Ca Cb C left right route := by
  simp only [node,circuitMap,FeatureCompilerMap.edges_map,parent_map]

#print axioms parent_value
#print axioms parent_cost
#print axioms node_value
#print axioms node_cost
#print axioms node_map

end Paper7.FeatureRouting
