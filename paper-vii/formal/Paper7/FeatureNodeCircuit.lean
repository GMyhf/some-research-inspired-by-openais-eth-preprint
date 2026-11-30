import Paper7.FeatureGateCircuit

namespace Paper7.FeatureNodeCircuit

open TreeDescent FeatureMoments FeatureTables FeatureGateCircuit FiniteArithmetic
open scoped BigOperators

variable {B I R : Type} [DecidableEq B] [CommSemiring R] {d : ℕ}

abbrev PairInput (I : Type) (d : ℕ) (Ea Eb : Finset B) :=
  I ⊕ ((Fin d × Choice Ea) ⊕ (Fin d × Choice Eb))

def pairPins (pins : B × Bool → I) (Ea Eb : Finset B) : B × Bool → PairInput I d Ea Eb :=
  fun z => .inl (pins z)

def pairLeft (Ea Eb : Finset B) (j : Fin d) (a : Choice Ea) : PairInput I d Ea Eb :=
  .inr (.inl (j,a))

def pairRight (Ea Eb : Finset B) (j : Fin d) (a : Choice Eb) : PairInput I d Ea Eb :=
  .inr (.inr (j,a))

noncomputable def edges (pins : B × Bool → I) (Ca Cb Ea Eb : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I) :
    Circuit R I (PairInput I d Ea Eb) :=
  .par (.wiring fun i => .inl i)
    (.par (edgeCircuit pins Ca Ea left) (edgeCircuit pins Cb Eb right))

noncomputable def affine (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (c : Fin d → R) (A D : Fin d → Fin d → R) : Circuit R I (Fin d × Choice C) :=
  .seq (edges pins Ca Cb (C∩Sa) (C∩Sb) left right)
    (collect (fun z => affineExpr (pairPins pins (C∩Sa) (C∩Sb)) Sa Sb C
      (pairLeft (C∩Sa) (C∩Sb)) (pairRight (C∩Sa) (C∩Sb)) (c z.1) (A z.1) (D z.1) z.2))

theorem affine_value (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hCa : Ca⊆Sa) (hCb : Cb⊆Sb) (hEa : C∩Sa⊆Ca) (hEb : C∩Sb⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (c : Fin d → R) (A D : Fin d → Fin d → R) (x : I → R)
    (f g : Fin d → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j))
    (hL : ∀ j a, x (left j a)=marginal (x ∘ pins) Sa Ca (f j) (context Ca a))
    (hR : ∀ j a, x (right j a)=marginal (x ∘ pins) Sb Cb (g j) (context Cb a))
    (j : Fin d) (a : Choice C) :
    evaluate (affine pins Sa Sb Ca Cb C left right c A D) x (j,a)=
      marginal (x ∘ pins) (Sa∪Sb) C
        (fun z => c j+(∑ k, A j k*f k z)+∑ k, D j k*g k z) (context C a) := by
  change evaluate (collect _) (evaluate (edges pins Ca Cb (C∩Sa) (C∩Sb) left right) x) (j,a)=_
  rw [collect_value]
  apply affineExpr_value _ Sa Sb C _ _ (c j) (A j) (D j) a _ f g hf hg
  · intro k b
    exact edgeCircuit_value pins Sa Ca (C∩Sa) hCa hEa left x f hf hL k b
  · intro k b
    exact edgeCircuit_value pins Sb Cb (C∩Sb) hCb hEb right x g hg hR k b

theorem affine_cost (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hEa : C∩Sa⊆Ca) (hEb : C∩Sb⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (c : Fin d → R) (A D : Fin d → Fin d → R) (r : ℕ) (hr : (Sa∪Sb).card≤r) :
    (affine pins Sa Sb Ca Cb C left right c A D).gates≤
      d*2^Ca.card*(Ca.card+2)+d*2^Cb.card*(Cb.card+2)+
        d*2^C.card*((2*d+1)*(2*r+3)) := by
  have h1 := edgeCircuit_cost (R:=R) pins Ca (C∩Sa) hEa left
  have h2 := edgeCircuit_cost (R:=R) pins Cb (C∩Sb) hEb right
  have h3 : (collect (fun z : Fin d × Choice C =>
      affineExpr (R:=R) (pairPins pins (C∩Sa) (C∩Sb)) Sa Sb C
        (pairLeft (C∩Sa) (C∩Sb)) (pairRight (C∩Sa) (C∩Sb)) (c z.1) (A z.1) (D z.1) z.2)).gates≤
      d*2^C.card*((2*d+1)*(2*r+3)) := by
    rw [collect_ops]
    calc
      _≤∑ _z : Fin d × Choice C, (2*d+1)*(2*r+3) :=
        Finset.sum_le_sum fun z _ => affineExpr_cost _ Sa Sb C _ _ _ _ _ _ r hr
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,choice_card,smul_eq_mul]
  simp only [affine,edges,Circuit.gates,zero_add]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

noncomputable def bilinear (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (T : Fin d → Fin d → Fin d → R) : Circuit R I (Fin d × Choice C) :=
  let Ea := (C∩Sa)∪(Sa∩Sb)
  let Eb := (C∩Sb)∪(Sa∩Sb)
  .seq (edges pins Ca Cb Ea Eb left right)
    (collect (fun z => bilinearExpr (pairPins pins Ea Eb) Sa Sb C
      (pairLeft Ea Eb) (pairRight Ea Eb) (T z.1) z.2))

theorem bilinear_value (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hCa : Ca⊆Sa) (hCb : Cb⊆Sb) (hEa : (C∩Sa)∪(Sa∩Sb)⊆Ca) (hEb : (C∩Sb)∪(Sa∩Sb)⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (T : Fin d → Fin d → Fin d → R) (x : I → R)
    (f g : Fin d → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j))
    (hL : ∀ j a, x (left j a)=marginal (x ∘ pins) Sa Ca (f j) (context Ca a))
    (hR : ∀ j a, x (right j a)=marginal (x ∘ pins) Sb Cb (g j) (context Cb a))
    (j : Fin d) (a : Choice C) :
    evaluate (bilinear pins Sa Sb Ca Cb C left right T) x (j,a)=
      marginal (x ∘ pins) (Sa∪Sb) C
        (fun z => ∑ k, ∑ l, T j k l*(f k z*g l z)) (context C a) := by
  change evaluate (collect _) (evaluate (edges pins Ca Cb _ _ left right) x) (j,a)=_
  rw [collect_value]
  apply bilinearExpr_value _ Sa Sb C _ _ (T j) a _ f g hf hg
  · intro k b
    exact edgeCircuit_value pins Sa Ca _ hCa hEa left x f hf hL k b
  · intro k b
    exact edgeCircuit_value pins Sb Cb _ hCb hEb right x g hg hR k b

theorem bilinear_cost (pins : B × Bool → I) (Sa Sb Ca Cb C : Finset B)
    (hEa : (C∩Sa)∪(Sa∩Sb)⊆Ca) (hEb : (C∩Sb)∪(Sa∩Sb)⊆Cb)
    (left : Fin d → Choice Ca → I) (right : Fin d → Choice Cb → I)
    (T : Fin d → Fin d → Fin d → R) :
    (bilinear pins Sa Sb Ca Cb C left right T).gates≤
      d*2^Ca.card*(Ca.card+2)+d*2^Cb.card*(Cb.card+2)+
        d*2^(C∪(Sa∩Sb)).card*(((Sa∩Sb)\C).card+3*d^2+d+2) := by
  have h1 := edgeCircuit_cost (R:=R) pins Ca _ hEa left
  have h2 := edgeCircuit_cost (R:=R) pins Cb _ hEb right
  have he := Finset.card_sdiff_add_card (Sa∩Sb) C
  have hp : 2^C.card*2^((Sa∩Sb)\C).card=2^(C∪(Sa∩Sb)).card := by
    rw [← pow_add]
    congr 1
    rw [Finset.union_comm] at he
    omega
  simp only [bilinear,edges,Circuit.gates,zero_add,collect_ops,bilinearExpr_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,choice_card,smul_eq_mul]
  have hre : d*2^C.card*(2^((Sa∩Sb)\C).card*(((Sa∩Sb)\C).card+3*d^2+d+2))=
      d*2^(C∪(Sa∩Sb)).card*(((Sa∩Sb)\C).card+3*d^2+d+2) := by
    calc
      _=d*(2^C.card*2^((Sa∩Sb)\C).card)*(((Sa∩Sb)\C).card+3*d^2+d+2) := by ring
      _=_ := by rw [hp]
  rw [hre]
  exact Nat.add_le_add_right (Nat.add_le_add h1 h2) _

noncomputable def inputExpr (pins : B × Bool → I) (i : B) (C : Finset B)
    (v : Bool → R) (a : Choice C) : Expr R I :=
  if i∈C then .atom (.inr (v (context C a i))) else
    .binary .add (.binary .mul (.atom (.inl (pins (i,false)))) (.atom (.inr (v false))))
      (.binary .mul (.atom (.inl (pins (i,true)))) (.atom (.inr (v true))))

theorem inputExpr_value (pins : B × Bool → I) (i : B) (C : Finset B)
    (v : Bool → R) (a : Choice C) (x : I → R) :
    exprValue x (inputExpr pins i C v a)=marginal (x ∘ pins) {i} C (fun z => v (z i)) (context C a) := by
  by_cases hi : i∈C
  · have he : ({i} : Finset B)\C=∅ := by
      ext j
      simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      intro h
      exact h.2 (h.1 ▸ hi)
    rw [inputExpr,if_pos hi,marginal,he,sumOut_empty]
    rfl
  · have he : ({i} : Finset B)\C={i} := by
      ext j
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · exact And.left
      · intro h; exact ⟨h,h ▸ hi⟩
    rw [inputExpr,if_neg hi,marginal,he,sumOut_singleton]
    simp [exprValue,operation]

omit [CommSemiring R] in
theorem inputExpr_cost (pins : B × Bool → I) (i : B) (C : Finset B)
    (v : Bool → R) (a : Choice C) : (inputExpr pins i C v a).ops≤3 := by
  unfold inputExpr
  split_ifs <;> simp [Expr.ops]

#print axioms affine_value
#print axioms affine_cost
#print axioms bilinear_value
#print axioms bilinear_cost
#print axioms inputExpr_value

end Paper7.FeatureNodeCircuit
