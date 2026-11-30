import Paper7.FeatureRouting

namespace Paper7.FeatureRoutedCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic FeatureProgram FeatureContexts

variable {B R : Type} [DecidableEq B] [CommSemiring R] {d : ℕ}

def GateData {n : ℕ} : FeatureProgram.Gate B R d n → Type
  | .bilinear _ _ T => {route : Fin d × Fin d → Fin d //
      ∀ j k l, T j k l=if route (k,l)=j then 1 else 0}
  | _ => Unit

def Data : {n : ℕ} → Program (FeatureProgram.Gate B R d) n → Type
  | _, .empty => Unit
  | _, .push p g => Data p × GateData g

noncomputable def node {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B) :
    Circuit R (FeatureCompiler.State d (fun i => C i.succ)) (Fin d × Choice (C 0)) :=
  match g,h with
  | .bilinear a b _,h => FeatureRouting.node (FeatureCompiler.pin (fun i => C i.succ))
      (supports (erase p) a) (supports (erase p) b) (C a.succ) (C b.succ) (C 0)
      (FeatureCompiler.table (fun i => C i.succ) a) (FeatureCompiler.table (fun i => C i.succ) b) h.val
  | g,_ => FeatureCompiler.node p g C

noncomputable def extend {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B) :
    Circuit R (FeatureCompiler.State d (fun i => C i.succ)) (FeatureCompiler.State d C) :=
  .seq (.par (.wiring fun i => .inl i) (node p g h C))
    (.wiring fun z => match z with
      | .inl b => .inl (.inl (.inl b))
      | .inr ⟨a,t⟩ => Fin.cases (fun t => .inl (.inr t))
          (fun k t => .inl (.inl (.inr ⟨k,t⟩))) a t)

noncomputable def compile : {n : ℕ} → (p : Program (FeatureProgram.Gate B R d) n) → Data p →
    (C : Fin n → Finset B) → Circuit R (B × Bool) (FeatureCompiler.State d C)
  | _, .empty, _, _ => .wiring fun z => match z with
      | .inl b => .inl b
      | .inr ⟨a,_⟩ => a.elim0
  | _, .push p g, h, C => .seq (compile p h.1 (fun i => C i.succ)) (extend p g h.2 C)

theorem node_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (h : GateData g) (C : Fin (n+1) → Finset B)
    (hC : ∀ a, C a⊆supports (erase (.push p g)) a) (hV : Valid (erase (.push p g)) C)
    (U : B × Bool → R) (j : Fin d) (a : Choice (C 0)) :
    evaluate (node p g h C) (FeatureCompiler.state p (fun i => C i.succ) U) (j,a)=
      marginal U (supports (erase (.push p g)) 0) (C 0)
        (fun x => values (.push p g) x 0 j) (context (C 0) a) := by
  cases g with
  | constant c => exact FeatureCompiler.node_correct p _ C hC hV U j a
  | input i v => exact FeatureCompiler.node_correct p _ C hC hV U j a
  | affine i k c A D => exact FeatureCompiler.node_correct p _ C hC hV U j a
  | bilinear i k T =>
    have hL : (C 0∩supports (erase p) i)∪(supports (erase p) i∩supports (erase p) k)⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : (C 0∩supports (erase p) k)∪(supports (erase p) i∩supports (erase p) k)⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    change evaluate (FeatureRouting.node _ _ _ _ _ _ _ _ h.val) _ (j,a)=
      marginal U (supports (erase p) i∪supports (erase p) k) (C 0)
        (fun x => ∑ k₁, ∑ l, T j k₁ l*(values p x i k₁*values p x k l)) (context (C 0) a)
    simp_rw [h.property]
    exact FeatureRouting.node_value (FeatureCompiler.pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      (hC i.succ) (hC k.succ) hL hR (FeatureCompiler.table (fun a => C a.succ) i)
      (FeatureCompiler.table (fun a => C a.succ) k) h.val (FeatureCompiler.state p (fun a => C a.succ) U)
      (fun l x => values p x i l) (fun l x => values p x k l)
      (fun l => value_depends p i l) (fun l => value_depends p k l)
      (fun _ _ => rfl) (fun _ _ => rfl) j a

theorem compile_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n) (h : Data p)
    (C : Fin n → Finset B) (hC : ∀ a, C a⊆supports (erase p) a) (hV : Valid (erase p) C)
    (U : B × Bool → R) : evaluate (compile p h C) U=FeatureCompiler.state p C U := by
  induction p with
  | empty =>
    funext z
    cases z with
    | inl b => rfl
    | inr z => exact z.1.elim0
  | push p g ih =>
    change evaluate (extend p g h.2 C) (evaluate (compile p h.1 (fun i => C i.succ)) U)=_
    rw [ih h.1 (fun i => C i.succ) (fun i => hC i.succ) hV.1]
    funext z
    cases z with
    | inl b => rfl
    | inr z =>
      rcases z with ⟨i,t⟩
      refine Fin.cases ?_ (fun k => ?_) i t
      · intro t; exact node_correct p g h.2 C hC hV U t.1 t.2
      · intro t; rfl

variable [Fintype B]

noncomputable def weighted {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (h : Data p) (out : Fin n) (j : Fin d) : Circuit R (B × Bool) Unit :=
  .seq (compile p h (emptyContexts (erase p)))
    (FeatureCompiler.finishExpr p (emptyContexts (erase p)) out j).compile

theorem weighted_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (h : Data p) (out : Fin n) (j : Fin d) (U : B × Bool → R) :
    evaluate (weighted p h out j) U ()=
      ∑ x : B → Bool, (∏ i, U (i,x i))*values p x out j := by
  change evaluate (FeatureCompiler.finishExpr p (emptyContexts (erase p)) out j).compile
    (evaluate (compile p h (emptyContexts (erase p))) U) ()=_
  rw [compile_correct p h _ (emptyContexts_subset (erase p)) (emptyContexts_valid (erase p)),compiled_expr]
  exact FeatureCompiler.finishExpr_value p _ out j (emptyContexts_subset (erase p) out) U

#print axioms node_correct
#print axioms compile_correct
#print axioms weighted_correct

end Paper7.FeatureRoutedCompiler
