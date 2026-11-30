import Paper7.AlgebraGridEncoding
import Paper7.AlgebraTreeCircuit

/-! v11 A3. The graph, all raw slot digits, actual trace selector, each
trace-specific tree and vertex layout, and the charged dense table volume
are joined in a single finite-precision theorem. -/

namespace Paper7.Grid

open TreeDescent GraphTensor SmallBall
open scoped BigOperators

private theorem pos_width {F : Type*} [Zero F] {w : ℕ} {v : Fin w → F} (hn : v≠0) : 0<w := by
  by_contra! hh
  apply hn
  funext i
  have hi := i.isLt
  omega

private theorem nonzero_children {F : Type*} [CommRing F] {w a b : ℕ}
    (m : (Fin a × Fin b) → Fin w → F) (u : Fin a → F) (v : Fin b → F)
    (h : tensorValue m u v≠0) : u≠0 ∧ v≠0 := by
  constructor
  · rintro rfl
    exact h (by simp [tensorValue])
  · rintro rfl
    exact h (by simp [tensorValue])

private theorem root_width_entries {F : Type*} [CommRing F] (t : Shape) (d : t.Tables F)
    (x : t.Index) (h : state t d x≠0) : t.width≤t.tableEntries := by
  cases t with
  | leaf a w =>
    have hh := x.isLt
    exact Nat.le_mul_of_pos_left _ (by omega : 0<a)
  | join w l r =>
    obtain ⟨hl,hr⟩ := nonzero_children d.2.2 (state l d.1 x.1) (state r d.2.1 x.2) h
    have hw := Nat.le_mul_of_pos_right w (Nat.mul_pos (pos_width hl) (pos_width hr))
    exact hw.trans (Nat.le_add_left _ _)

theorem live_table_bond_cost {F : Type*} [CommRing F] {t : Shape} (p : Path t)
    (d : t.Tables F) (x : t.Index) (live : state t d x≠0) :
    p.branch.width≤t.tableEntries := by
  induction p with
  | root t => exact root_width_entries t d x live
  | @left l r w p ih =>
    have h := (nonzero_children d.2.2 (state l d.1 x.1) (state r d.2.1 x.2) live).1
    exact (ih d.1 x.1 h).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | @right l r w p ih =>
    have h := (nonzero_children d.2.2 (state l d.1 x.1) (state r d.2.1 x.2) live).2
    exact (ih d.2.1 x.2 h).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

/-- Every realized trace may have its own shape, ordering and arbitrary
fraction-field tables. The successful trace is realized by the exhibited
input. Its proper bond and its full dense table volume obey the stated
grid lower bound. Here the grid side length is n+1. -/
theorem adaptive_grid_width {O A K ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (n Q T b pr : ℕ) (hn : 1≤n) (hQ : 2≤Q) (hp : b*(n+1)^2+T≤pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (P : ι → Indices (slotSizes n Q) → K) (pres : ∀i, TreePresentation K n Q (P i))
    (sel : Inputs (DVRWord O T) (slotSizes n Q) → ι) (realized : Function.Surjective sel)
    (out : Inputs (DVRWord O T) (slotSizes n Q) → K)
    (shadow : ∀ x, DivAt (φ π) pr
      (eval (fun z => algebraMap A K ((φ π)^b*φ (lift z))) (slotSizes n Q) (P (sel x)) x-out x))
    (correct : ∀ x, DivAt (φ π) pr
      (out x - algebraMap A K (eval (fun z => (φ π)^b*φ (lift z))
        (slotSizes n Q) (targetTensor A n Q) x)))
    (budget : (Fintype.card ι : ℚ)*exactTail (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹
      ((n+1)^2) T < 1) :
    ∃ (i : ι) (_ : ∃ x, sel x=i) (p : Path (pres i).tree), p.proper ∧
      Q^((n+1) ⌈/⌉ 3) ≤ p.branch.width ∧ p.branch.width ≤ (pres i).tree.tableEntries := by
  classical
  obtain ⟨i,real,good⟩ := adaptive_fractional_extraction φ hπ hφ T b 1 pr (by decide) (slotSizes n Q)
    (by simpa [slotSizes_length] using hp) lift hlift P (targetTensor A n Q) sel realized out shadow correct
    (by simpa only [slotSizes_length] using budget)
  choose a ha using good
  let c j := targetTensor A n Q j+(φ π)^1*a j
  let res := IsLocalRing.residue A
  have hπ0 : res (φ π) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hφ,Ideal.mem_span_singleton]
  have hres (z : GridAssignment n Q) :
      res (c (gridIndex n Q z)) = value (@ends n) (fun _ => Fin Q) (IsLocalRing.ResidueField A) z := by
    simp only [c,map_add,map_mul,map_pow,hπ0,zero_pow (by decide : 1≠0),zero_mul,add_zero]
    exact map_targetTensor res n Q z
  have hQ0 : 0<Q := by omega
  obtain ⟨p,hp0,hp1⟩ := integral_grid_width res n Q hn hQ0 (P i) (pres i) c ha hres
  let z : GridAssignment n Q := fun _ _ _ _ => ⟨0,hQ0⟩
  let j := (pres i).tree.pack (fun v => (pres i).code v (z ((pres i).layout v)))
  have hz : res (c (gridIndex n Q z)) = 1 := by
    rw [hres]
    simp [value,Consistent,z]
  have live : state (pres i).tree (pres i).tables j≠0 := by
    intro hz0
    have hfield : P i (gridIndex n Q z)=0 :=
      ((pres i).represents z).symm.trans (congrFun hz0 (pres i).root)
    have hc0 : c (gridIndex n Q z)=0 := by
      apply IsFractionRing.injective A K
      rw [← ha,hfield,map_zero]
    rw [hc0,map_zero] at hz
    exact zero_ne_one hz
  exact ⟨i,real,p,hp0,hp1,live_table_bond_cost p _ j live⟩

#print axioms live_table_bond_cost
#print axioms adaptive_grid_width

end Paper7.Grid
