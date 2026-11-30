import Paper7.AlgebraPermissionPacking
import Paper7.AlgebraCoordinateMass
import Paper7.AlgebraFrozenFrame

/-! The original subdivided permission formula supplies the wire count in
the frozen D root's printed precision. At each retained ordinate the excess
pays for the exact packing shift and the block-decoder price. -/

namespace Paper7.PermissionBudget

open PhysicalCells NativeMesh NativePackets NativeBudget NativeShadow NativeNetwork PermissionPacking
open scoped Classical

def blocks (w u : ℕ) := (w + u - 1) / u
def loss (w u : ℕ) := w + blocks w u * (2 ^ u - 1)

theorem scale_lower {a u : ℕ} (mesh : 2 * u ≤ a) (t : Points a u) :
    2 ^ (u + 1) ≤ scale t := by
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have depth := t.property.2
  omega

theorem block_budget {a u M w : ℕ} (mesh : 2 * u ≤ a) (hu : 0 < u)
    (mass : w ≤ 3 * M) (t : Points a u) : loss w u ≤ extra M t := by
  have scale1 : 2 ^ u ≤ scale t :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ u)).trans (scale_lower mesh t)
  have scale2 : u ≤ scale t := Nat.lt_two_pow_self.le.trans scale1
  have count : blocks w u ≤ height M u :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right mass u) 1)
  have p : w ≤ height M u * scale t :=
    mass.trans ((height_budget hu).trans (Nat.mul_le_mul_left _ scale2))
  have c : blocks w u * (2 ^ u - 1) ≤ height M u * scale t :=
    Nat.mul_le_mul count ((Nat.sub_le ..).trans scale1)
  unfold loss extra
  rw [Nat.mul_assoc]
  omega

variable {N K : ℕ} {S R : Type} [CommRing S] [CommRing R]
  (root : Fin N) (seed : HCPermissions.P (K := K) (HCSwitch.loopless N) → Bool)

abbrev width (N K : ℕ) := Fintype.card (CopyCuts.Port N K)
noncomputable abbrev vars := Fintype.card (OccurrenceCycle.Copy
  (HCPermissions.template (K := K) (HCSwitch.loopless N) root))
noncomputable abbrev Net := CoordinateMass.net (R := R) root seed

noncomputable def owner (G : Frozen S (Net (R := R) root seed)) (t : G.Point)
    (p : CopyCuts.Port N K) : Fin 64 :=
  (G.views t).rg ((Net (R := R) root seed).left (inWire root seed p))

theorem room (G : Frozen S (Net (R := R) root seed)) (mesh : 2 * G.u ≤ G.a) (t : G.Point) :
    let w := width N K
    let n := vars (K := K) root
    2 * w ≤ n + 1 ∧ n + 1 + loss w G.u ≤ G.index n t + 1 := by
  have h := original_size root seed
  have m : 6 * width N K ≤ wires G.F.P := by
    rw [wire_count]
    exact h.2
  have paid := block_budget mesh G.hu (by omega : width N K ≤ 3 * wires G.F.P) t
  dsimp only
  have n : 3 * width N K ≤ vars (K := K) root := h.1
  unfold Frozen.index
  omega

theorem original (large : 2 ≤ N) (copies : 0 < K) (G : Frozen S (Net (R := R) root seed))
    (mesh : 2 * G.u ≤ G.a) (t : G.Point) (index : CopyCuts.Port N K ≃ Fin (width N K)) :
    let w := width N K
    let n := vars (K := K) root
    let q := G.index n t + 1
    let own := owner root seed G t
    2 * w ≤ n + 1 ∧ n + 1 + loss w G.u ≤ q ∧ ∀ x : CopyCuts.Port N K → Bool,
      (2 ^ w ∣ (high q index own x).val - 1) ∧
      ((high q index own x).val - 1) / 2 ^ w % 2 ^ w = number index x ∧
      recover index q (high q index own x) = x := by
  have h := room root seed G mesh t
  have pos : 0 < width N K := by
    change 0 < PhysicalCells.P (N := N) (K := K)
    rw [pin_dimension, edge_dimension]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) copies
  have q : 2 * width N K ≤ G.index (vars (K := K) root) t + 1 := by
    dsimp only at h; omega
  refine ⟨h.1, h.2, fun x => ?_⟩
  have z := quotient _ q pos index (owner root seed G t) x
  exact ⟨z.1, z.2, recover_all _ q pos index _ x⟩

#print axioms scale_lower
#print axioms block_budget
#print axioms room
#print axioms original

end Paper7.PermissionBudget
