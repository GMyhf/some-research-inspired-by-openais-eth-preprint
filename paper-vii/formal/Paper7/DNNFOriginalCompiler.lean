import Paper7.DNNFOriginalRecords
import Paper7.DNNFOriginalNormalization

/-! Registering an ordinary decomposition in postorder preserves its relation,
its per-node variable ownership and its maximum bag size. This connects the
constructed normalized records to the five-gate-per-state compiler. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree

variable {V W : Type} [DecidableEq V] [DecidableEq W]

namespace Binary

theorem sub_valid (t : Binary V) (i : t.Occ) (h : t.valid) : (t.sub i).valid := by
  induction t with
  | leaf => exact h
  | pass b q ih => cases i with | none => exact h | some j => exact ih j h.1
  | forget v q ih => cases i with | none => exact h | some j => exact ih j h.1
  | join b p q hp hq =>
    rcases i with _ | i | j
    · exact h
    · exact hp i h.1
    · exact hq j h.2.1

theorem sub_bounded (t : Binary V) (i : t.Occ) (w : ℕ) (h : t.bounded w) :
    (t.sub i).bounded w := by
  induction t with
  | leaf => exact h
  | pass b q ih => cases i with | none => exact h | some j => exact ih j h.2
  | forget v q ih => cases i with | none => exact h | some j => exact ih j h.2
  | join b p q hp hq =>
    rcases i with _ | i | j
    · exact h
    · exact hp i h.2.1
    · exact hq j h.2.2

theorem registered_owned (t : Binary V) (i : Fin t.size) :
    t.registered.owned i = (t.item i).owned := by
  rw [Nice.owned.eq_1]
  apply owns_step
  intro j hj
  let k := t.child i j hj
  exact (registered_owned t (down i k)).trans
    (congrArg Binary.owned (child_item t i j hj))
termination_by i.val
decreasing_by exact k.isLt

theorem registered_actual (t : Binary V) (z : V → Bool) (i : Fin t.size) :
    t.registered.actual z i ↔ (t.item i).holds z := by
  rw [Nice.actual.eq_1]
  apply accepts_step
  intro j hj
  let k := t.child i j hj
  rw [registered_actual t z (down i k), child_item]
termination_by i.val
decreasing_by exact k.isLt

theorem registered_valid (t : Binary V) (h : t.valid) : t.registered.Valid := by
  intro i
  have good : localOK (t.registered.bag i) (t.registered.step i)
      (fun j => t.registered.bag (down i j))
      (fun j => t.registered.owned (down i j)) := by
    apply valid_step
    · intro j hj
      change (t.item (down i (t.child i j hj))).bag = _
      rw [child_item]
    · intro j hj
      rw [registered_owned, child_item]
    · exact sub_valid t _ h
  cases step : t.registered.step i <;> simp only [step, localOK] at good <;> exact good

theorem registered_bounded (t : Binary V) (w : ℕ) (hw : t.bounded w)
    (i : Fin t.size) : (t.registered.bag i).card ≤ w :=
  bounded_root _ _ (sub_bounded t _ w hw)

end Binary

namespace Tree

theorem layout (t : Tree V) (w : ℕ) (conn : t.connected) (bw : t.bounded w) :
    t.closed.registered.Valid ∧ t.closed.registered.bag t.closed.registered.root = ∅ ∧
    (∀ i, (t.closed.registered.bag i).card ≤ w) ∧ t.closed.size ≤ t.size * (w+3) ∧
    ∀ z, t.closed.registered.actual z t.closed.registered.root ↔ t.holds z := by
  obtain ⟨empty, ok, bounded, size, truth⟩ := root_tree t w conn bw
  refine ⟨t.closed.registered_valid ok, ?_, t.closed.registered_bounded w bounded, size, ?_⟩
  · change (t.closed.item t.closed.registered.root).bag = ∅
    rw [Binary.registered_top, empty]
  · intro z
    rw [Binary.registered_actual, Binary.registered_top]
    exact truth z

theorem compile_relation (t : Tree V) (w : ℕ) (conn : t.connected) (bw : t.bounded w) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧
      C.Decomp ∧ C.Deterministic ∧ ∀ z, C.sem z C.root ↔ t.holds z := by
  obtain ⟨ok, empty, width, size, truth⟩ := layout t w conn bw
  obtain ⟨C, hd, det, sem⟩ := t.closed.registered.compile_deterministic width ok empty
  exact ⟨_, C, Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right _ size),
    hd, det, fun z => (sem z).trans (truth z)⟩

theorem compile_projection (t : Tree (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (bw : t.bounded w) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧
      C.Decomp ∧ ∀ x, C.sem x C.root ↔ ∃ y : W → Bool, t.holds (Sum.elim x y) := by
  obtain ⟨ok, empty, width, size, truth⟩ := layout t w conn bw
  obtain ⟨C, hd, sem⟩ := t.closed.registered.compile_existential width ok empty
  exact ⟨_, C, Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right _ size),
    hd, fun x => (sem x).trans (exists_congr (fun y => truth (Sum.elim x y)))⟩

theorem compile_unique_projection (t : Tree (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (bw : t.bounded w) (unique : ∀ (x : V → Bool) (y z : W → Bool),
      t.holds (Sum.elim x y) → t.holds (Sum.elim x z) → y = z) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧ C.Decomp ∧
      C.Deterministic ∧ ∀ x, C.sem x C.root ↔ ∃ y : W → Bool, t.holds (Sum.elim x y) := by
  obtain ⟨ok, empty, width, size, truth⟩ := layout t w conn bw
  have uniqueTable (x : V → Bool) (y z : W → Bool)
      (hy : t.closed.registered.actual (Sum.elim x y) t.closed.registered.root)
      (hz : t.closed.registered.actual (Sum.elim x z) t.closed.registered.root) : y = z :=
    unique x y z ((truth _).mp hy) ((truth _).mp hz)
  obtain ⟨C, hd, det, sem⟩ := t.closed.registered.compile_unique width ok empty uniqueTable
  exact ⟨_, C, Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right _ size), hd, det,
    fun x => (sem x).trans (exists_congr (fun y => truth (Sum.elim x y)))⟩

end Tree
end Paper7.DNNF.OrdinaryTree

#print axioms Paper7.DNNF.OrdinaryTree.Binary.registered_owned
#print axioms Paper7.DNNF.OrdinaryTree.Binary.registered_actual
#print axioms Paper7.DNNF.OrdinaryTree.Tree.layout
#print axioms Paper7.DNNF.OrdinaryTree.Tree.compile_relation
#print axioms Paper7.DNNF.OrdinaryTree.Tree.compile_projection
#print axioms Paper7.DNNF.OrdinaryTree.Tree.compile_unique_projection
