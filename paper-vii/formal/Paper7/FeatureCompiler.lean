import Paper7.FeatureNodeCircuit

/-! Compilation of the whole shared feature program. Each previously
computed context table is preserved by wire references. Extra edge tables
are explicitly emitted before the parent table, and every gate is charged. -/

namespace Paper7.FeatureCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic
open FeatureProgram FeatureContexts

variable {B R : Type} [DecidableEq B] [CommSemiring R] {d : ℕ}

abbrev Port {n : ℕ} (d : ℕ) (C : Fin n → Finset B) := (a : Fin n) × (Fin d × Choice (C a))
abbrev State {n : ℕ} (d : ℕ) (C : Fin n → Finset B) := (B × Bool) ⊕ Port d C

def pin {n : ℕ} (C : Fin n → Finset B) : B × Bool → State d C := Sum.inl
def table {n : ℕ} (C : Fin n → Finset B) (a : Fin n) (j : Fin d) (b : Choice (C a)) : State d C :=
  .inr ⟨a,(j,b)⟩

noncomputable def node {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B) :
    Circuit R (State d (fun i => C i.succ)) (Fin d × Choice (C 0)) :=
  let Ct := fun i => C i.succ
  let S := supports (erase p)
  match g with
  | .constant c => collect fun z => .atom (.inr (c z.1))
  | .input i v => collect fun z => FeatureNodeCircuit.inputExpr (pin Ct) i (C 0) (fun b => v b z.1) z.2
  | .affine a b c A D => FeatureNodeCircuit.affine (pin Ct) (S a) (S b) (Ct a) (Ct b) (C 0)
      (table Ct a) (table Ct b) c A D
  | .bilinear a b T => FeatureNodeCircuit.bilinear (pin Ct) (S a) (S b) (Ct a) (Ct b) (C 0)
      (table Ct a) (table Ct b) T

noncomputable def extend {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B) :
    Circuit R (State d (fun i => C i.succ)) (State d C) :=
  .seq (.par (.wiring fun i => .inl i) (node p g C))
    (.wiring fun z => match z with
      | .inl b => .inl (.inl (.inl b))
      | .inr ⟨a,t⟩ => Fin.cases (fun t => .inl (.inr t))
          (fun k t => .inl (.inl (.inr ⟨k,t⟩))) a t)

noncomputable def compile : {n : ℕ} → (p : Program (FeatureProgram.Gate B R d) n) →
    (C : Fin n → Finset B) → Circuit R (B × Bool) (State d C)
  | _, .empty, _ => .wiring fun z => match z with
      | .inl b => .inl b
      | .inr ⟨a,_⟩ => a.elim0
  | _, .push p g, C => .seq (compile p (fun i => C i.succ)) (extend p g C)

def state {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (U : B × Bool → R) : State d C → R :=
  Sum.elim U (fun z => marginal U (supports (erase p) z.1) (C z.1)
    (fun x => values p x z.1 z.2.1) (context (C z.1) z.2.2))

theorem node_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (g : FeatureProgram.Gate B R d n) (C : Fin (n+1) → Finset B)
    (hC : ∀ a, C a⊆supports (erase (.push p g)) a)
    (hV : Valid (erase (.push p g)) C) (U : B × Bool → R) (j : Fin d) (a : Choice (C 0)) :
    evaluate (node p g C) (state p (fun i => C i.succ) U) (j,a)=
      marginal U (supports (erase (.push p g)) 0) (C 0)
        (fun x => values (.push p g) x 0 j) (context (C 0) a) := by
  cases g with
  | constant c =>
    rw [node,collect_value]
    change c j=marginal U ∅ (C 0) (fun _ => c j) (context (C 0) a)
    simp only [marginal,Finset.empty_sdiff,sumOut_empty]
  | input i v =>
    rw [node,collect_value]
    exact FeatureNodeCircuit.inputExpr_value _ i (C 0) (fun b => v b j) a _
  | affine i k c A D =>
    have hL : C 0∩supports (erase p) i⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : C 0∩supports (erase p) k⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    exact FeatureNodeCircuit.affine_value (pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      (hC i.succ) (hC k.succ) hL hR (table (fun a => C a.succ) i)
      (table (fun a => C a.succ) k) c A D (state p (fun a => C a.succ) U)
      (fun l x => values p x i l) (fun l x => values p x k l)
      (fun l => value_depends p i l) (fun l => value_depends p k l)
      (fun _ _ => rfl) (fun _ _ => rfl) j a
  | bilinear i k T =>
    have hL : (C 0∩supports (erase p) i)∪(supports (erase p) i∩supports (erase p) k)⊆C i.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 i
    have hR : (C 0∩supports (erase p) k)∪(supports (erase p) i∩supports (erase p) k)⊆C k.succ := by
      simpa [erase,Valid,FeatureProgram.Gate.shape,FeatureContexts.Gate.edge,
        FeatureContexts.Gate.parents,FeatureContexts.Gate.overlap] using hV.2 k
    exact FeatureNodeCircuit.bilinear_value (pin (fun a => C a.succ))
      (supports (erase p) i) (supports (erase p) k) (C i.succ) (C k.succ) (C 0)
      (hC i.succ) (hC k.succ) hL hR (table (fun a => C a.succ) i)
      (table (fun a => C a.succ) k) T (state p (fun a => C a.succ) U)
      (fun l x => values p x i l) (fun l x => values p x k l)
      (fun l => value_depends p i l) (fun l => value_depends p k l)
      (fun _ _ => rfl) (fun _ _ => rfl) j a

theorem compile_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (hC : ∀ a, C a⊆supports (erase p) a)
    (hV : Valid (erase p) C) (U : B × Bool → R) : evaluate (compile p C) U=state p C U := by
  induction p with
  | empty =>
    funext z
    cases z with
    | inl b => rfl
    | inr z => exact z.1.elim0
  | push p g ih =>
    change evaluate (extend p g C) (evaluate (compile p (fun i => C i.succ)) U)=_
    rw [ih (fun i => C i.succ) (fun i => hC i.succ) hV.1]
    funext z
    cases z with
    | inl b => rfl
    | inr z =>
      rcases z with ⟨i,t⟩
      refine Fin.cases ?_ (fun k => ?_) i t
      · intro t
        exact node_correct p g C hC hV U t.1 t.2
      · intro t
        rfl

theorem computed_contexts_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (U : B × Bool → R) :
    evaluate (compile p (emptyContexts (erase p))) U=state p (emptyContexts (erase p)) U :=
  compile_correct p _ (emptyContexts_subset (erase p)) (emptyContexts_valid (erase p)) U

#print axioms node_correct
#print axioms compile_correct
#print axioms computed_contexts_correct

end Paper7.FeatureCompiler
