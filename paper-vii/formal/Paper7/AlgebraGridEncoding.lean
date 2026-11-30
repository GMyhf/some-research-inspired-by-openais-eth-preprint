import Paper7.AlgebraGridWidth
import Paper7.AlgebraAdaptive

/-! Canonical set-multilinear input slots for the square grid. Each real
vertex enumerates exactly the tuples on its incident edge ends. -/

namespace Paper7.Grid

open TreeDescent GraphTensor SmallBall

def widths : {n : ℕ} → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | n+1, f => f 0 :: widths (fun i : Fin n => f i.succ)

private theorem widths_length {n : ℕ} (f : Fin n → ℕ) : (widths f).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (fun i => f i.succ))

noncomputable def tupleIndices : {n : ℕ} → (f : Fin n → ℕ) → ((i : Fin n) → Fin (f i)) ≃ Indices (widths f)
  | 0, _ => Equiv.ofUnique _ Unit
  | n+1, f => (Fin.consEquiv (fun i => Fin (f i))).symm.trans
      ((Equiv.refl _).prodCongr (tupleIndices (fun i : Fin n => f i.succ)))

noncomputable def vertexEnum (n : ℕ) : Fin ((n+1)^2) ≃ Vertex n :=
  (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact card_vertices n)).symm

noncomputable def slotSizes (n Q : ℕ) : List ℕ :=
  widths (fun i : Fin ((n+1)^2) => Fintype.card (VertexSlot n Q (vertexEnum n i)))

theorem slotSizes_length (n Q : ℕ) : (slotSizes n Q).length=(n+1)^2 := widths_length _

noncomputable def gridIndex (n Q : ℕ) : GridAssignment n Q ≃ Indices (slotSizes n Q) :=
  (Equiv.piCongrLeft (VertexSlot n Q) (vertexEnum n)).symm.trans
    ((Equiv.piCongrRight (fun i => Fintype.equivFin (VertexSlot n Q (vertexEnum n i)))).trans (tupleIndices _))

noncomputable def targetTensor (R : Type*) [Zero R] [One R] (n Q : ℕ) :
    Indices (slotSizes n Q) → R := fun i =>
  value (@ends n) (fun _ => Fin Q) R ((gridIndex n Q).symm i)

theorem map_targetTensor {A F : Type*} [CommRing A] [CommRing F] (f : A →+* F) (n Q : ℕ)
    (z : GridAssignment n Q) :
    f (targetTensor A n Q (gridIndex n Q z)) = value (@ends n) (fun _ => Fin Q) F z := by
  classical
  by_cases h : Consistent (@ends n) (fun _ => Fin Q) z <;> simp [targetTensor,value,h]

private theorem pack_onto (t : Shape) : Function.Surjective t.pack := by
  induction t with
  | leaf a w => exact fun x => ⟨fun _ => x,rfl⟩
  | join w l r il ir =>
    rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := il x
    obtain ⟨b,hb⟩ := ir y
    let g : (Shape.join w l r).Assignment := fun v => match v with
      | .inl i => a i
      | .inr j => b j
    exact ⟨g,Prod.ext ha hb⟩

/-- A trace may use any binary shape, root coordinate, layout, and local
numberings. Its representation contract is equality for every actual
one-entry-per-vertex coefficient. -/
structure TreePresentation (K : Type*) [Field K] (n Q : ℕ) (P : Indices (slotSizes n Q) → K) where
  tree : Shape
  tables : tree.Tables K
  root : Fin tree.width
  layout : tree.Leaf ≃ Vertex n
  code : ∀ v, VertexSlot n Q (layout v) ≃ Fin (tree.arity v)
  represents : ∀ z : GridAssignment n Q,
    state tree tables (tree.pack (fun v => code v (z (layout v)))) root = P (gridIndex n Q z)

private theorem trace_index_onto {K : Type*} [Field K] {n Q : ℕ} {P : Indices (slotSizes n Q) → K}
    (T : TreePresentation K n Q P) : Function.Surjective
      (fun z : GridAssignment n Q => T.tree.pack (fun v => T.code v (z (T.layout v)))) := by
  let eqv := (Equiv.piCongrLeft (VertexSlot n Q) T.layout).symm.trans (Equiv.piCongrRight T.code)
  exact (pack_onto T.tree).comp eqv.surjective

/-- Fraction-field tree width for every integral raw tensor with the
grid tensor as its full residue. It uses A2 on the actual presentation
and an explicitly reconstructed root linear functional. -/
theorem integral_grid_width {A K F : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field F] (res : A →+* F)
    (n Q : ℕ) (hn : 1≤n) (hQ : 0<Q) (P : Indices (slotSizes n Q) → K)
    (T : TreePresentation K n Q P) (c : Indices (slotSizes n Q) → A)
    (hint : ∀ j, P j=algebraMap A K (c j))
    (hres : ∀z, res (c (gridIndex n Q z)) = value (@ends n) (fun _ => Fin Q) F z) :
    ∃ p : Path T.tree, p.proper ∧ Q^((n+1) ⌈/⌉ 3) ≤ p.branch.width := by
  classical
  let idx (z : GridAssignment n Q) := T.tree.pack (fun v => T.code v (z (T.layout v)))
  choose z hz using trace_index_onto T
  let cTree (j : T.tree.Index) := c (gridIndex n Q (z j))
  have hTree (j : T.tree.Index) : state T.tree T.tables j T.root = algebraMap A K (cTree j) := by
    exact ((congrArg (fun a => state T.tree T.tables a T.root) (hz j)).symm.trans
      (T.represents (z j))).trans (hint _)
  obtain ⟨D,a,_,hh⟩ := fraction_tree_descent A K T.tree T.tables T.root cTree hTree
  let w : (Fin T.tree.width → F) →ₗ[F] F := {
    toFun v := ∑ i, v i*res (a i)
    map_add' u v := by simp [add_mul,Finset.sum_add_distrib]
    map_smul' u v := by simp [Finset.mul_sum,mul_assoc] }
  refine grid_tree_width n Q hn hQ T.tree (mapTables res T.tree D) w T.layout (fun v => T.code v) ?_
  intro u
  have hc : cTree (idx u)=c (gridIndex n Q u) := by
    apply IsFractionRing.injective A K
    exact ((hTree _).symm.trans (T.represents u)).trans (hint _)
  exact ((hh F res (idx u)).trans (congrArg res hc)).trans (hres u)

#print axioms slotSizes_length
#print axioms map_targetTensor
#print axioms integral_grid_width

end Paper7.Grid
