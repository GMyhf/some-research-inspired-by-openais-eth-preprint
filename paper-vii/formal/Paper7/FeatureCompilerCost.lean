import Paper7.FeatureCompiler
import Paper7.FeatureCost

namespace Paper7.FeatureCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic
open FeatureProgram FeatureContexts FeatureCost
open scoped BigOperators

variable {B R : Type} [DecidableEq B] [Fintype B] [CommSemiring R] {d : ℕ}

def WidthAtMost {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (w : ℕ) : Prop :=
  ∀ a, (C a ∪ overlaps (erase p) a).card≤w

omit [Fintype B] [CommSemiring R] in
theorem WidthAtMost.context {n w : ℕ} {p : Program (FeatureProgram.Gate B R d) n}
    {C : Fin n → Finset B} (h : WidthAtMost p C w) (a : Fin n) : (C a).card≤w :=
  (Finset.card_le_card Finset.subset_union_left).trans (h a)

theorem node_cost {n w : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B)
    (hV : Valid (erase (.push p g)) C) (hW : WidthAtMost (.push p g) C w) :
    (node p g C).gates≤charge (Fintype.card B) d w := by
  cases g with
  | constant c => simp [node,collect_ops,Expr.ops]
  | input i v =>
    rw [node,collect_ops]
    calc
      _≤∑ _ : Fin d × Choice (C 0), 3 :=
        Finset.sum_le_sum fun z _ => FeatureNodeCircuit.inputExpr_cost _ i (C 0) _ z.2
      _=3*(d*2^(C 0).card) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
          choice_card,smul_eq_mul,mul_comm]
      _≤_ := input_bound _ _ _ _ (hW.context 0)
  | affine i k c A D =>
    have hL : C 0∩supports (erase p) i⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : C 0∩supports (erase p) k⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    exact (FeatureNodeCircuit.affine_cost (pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      hL hR (table (fun a => C a.succ) i) (table (fun a => C a.succ) k) c A D _
      (Finset.card_le_univ _)).trans
        (total_affine _ _ _ _ _ _ (Finset.card_le_univ _) (Finset.card_le_univ _)
          (hW.context i.succ) (hW.context k.succ) (hW.context 0))
  | bilinear i k T =>
    have hL : (C 0∩supports (erase p) i)∪(supports (erase p) i∩supports (erase p) k)⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : (C 0∩supports (erase p) k)∪(supports (erase p) i∩supports (erase p) k)⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    exact (FeatureNodeCircuit.bilinear_cost (pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      hL hR (table (fun a => C a.succ) i) (table (fun a => C a.succ) k) T).trans
        (total_bilinear _ _ _ _ _ _ _ (Finset.card_le_univ _) (Finset.card_le_univ _)
          (hW.context i.succ) (hW.context k.succ) (hW 0) (Finset.card_le_univ _))

theorem compile_cost {n w : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (hV : Valid (erase p) C) (hW : WidthAtMost p C w) :
    (compile p C).gates≤n*charge (Fintype.card B) d w := by
  induction p with
  | empty => simp [compile,Circuit.gates]
  | push p g ih =>
    have h1 := ih (fun a => C a.succ) hV.1 (fun a => hW a.succ)
    have h2 := node_cost p g C hV hW
    simp only [compile,extend,Circuit.gates,zero_add,add_zero]
    calc
      _≤_ := Nat.add_le_add h1 h2
      _=_ := by ring

theorem computed_contexts_cost {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n) :
    (compile p (emptyContexts (erase p))).gates≤
      n*charge (Fintype.card B) d (width (erase p)) :=
  compile_cost p _ (emptyContexts_valid (erase p)) (context_union_le_width (erase p))

#print axioms node_cost
#print axioms compile_cost
#print axioms computed_contexts_cost

end Paper7.FeatureCompiler
