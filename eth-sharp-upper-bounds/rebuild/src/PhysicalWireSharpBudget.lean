import NativeBucketGeometry
import WireBudgetAtDensity

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.Menu

private theorem all_indices (a : Base) : (indices a).toFinset = Finset.univ := by
  ext q
  rcases q with ⟨g,h⟩
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true, indices]
  exact List.mem_product.mpr ⟨List.mem_finRange g, List.mem_finRange h⟩

/-- The actual ordered physical wires have exactly the width used in the
mode bound; no alternate ordering or padding is counted as implicit. -/
theorem exact_wire_measure (a : Base) (d : Slot a → Nat) :
    (wirePairs a d).length = ∑ q, (sAt a d q).width := by
  have hn : (indices a).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  rw [counted_wires, ← List.sum_toFinset (fun q => (sAt a d q).width) hn, all_indices]

theorem physical_wires_at_density (a : Base) (d : Slot a → Nat) {n K A C c : Nat}
    (hn : 4 ≤ n) (hJ : a.J*a.J ≤ A*n) (hK : K ≤ C*n)
    (hlegal : ∀ q, d q ≤ (sAt a d q).b.Ngh) (hmode : (∑ q, d q) ≤ K)
    (hinc : (∑ q, (sAt a d q).b.Ngh) ≤ K*(Nat.clog 2 n)^c) :
    (wirePairs a d).length ≤ (A+C*(c+3))*(n*officialDensity n) := by
  rw [exact_wire_measure]
  simpa only [Selection.width, Selection.count] using
    (wire_budget_at_density (Finset.univ : Finset (Slot a)) (fun q => (sAt a d q).b.Ngh)
      d hn (by simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hJ)
      hK (fun q _ => hlegal q) hmode hinc)

#print axioms exact_wire_measure
#print axioms physical_wires_at_density
end SharpETH.Compact.NativeBucket.Width.Menu


