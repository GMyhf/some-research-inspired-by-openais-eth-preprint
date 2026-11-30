import Paper7.AlgebraPermissionUniversalRouting
import Paper7.FinitePrecisionMenuPowers

/-! At both selected original grid words the signed matching predicate
is proved from the same root Cauchy matrix used by the child. -/
namespace Paper7.PermissionUniversalMatrix
open FinitePrecision NativeCauchy NativePackets ModeLabels MeshRatio PermissionUniversalRight PermissionUniversalRouting
variable {a B:ℕ} {R:Type} [CommRing R] (φ:TruncatedProbeMenu.Base→+*R) (G:Layout a B)

include φ
theorem right (ha:0<a):Matched (weights G (last (a+1)) (0:R)) (last (a+1)) (coeff a:R):=by
  intro p i j;change probe R (origin a) (last (a+1)) (address G i j) 0=_
  rw [shift G φ ha,node_right]
  have u:=(G.colSlot p j).isLt;have v:=(G.rowSlot p i).isLt;have pos:=Nat.two_pow_pos a
  have same:((G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1) ↔ ((2^a:ℕ):ℤ)-1=((G.colSlot p j).val:ℤ)-((G.rowSlot p i).val:ℤ):=by omega
  by_cases h:(G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1
  · rw [if_pos h,if_pos (same.mp h)]
  · rw [if_neg h,if_neg (fun v=>h (same.mpr v))]

theorem previous:Matched (weights G (prev a) (0:R)) (prev a) (-1:R):=by
  intro p i j;change probe R (origin a) (prev a) (address G i j) 0=_
  have eq:prev a=address G i j ↔ node (origin a) (prev a)=(G.colSlot p j).val-(G.rowSlot p i).val:=by
    constructor
    · intro h;rw [h,address_gap]
    · intro h;have z:=(address_gap G i j).trans h.symm;apply ZMod.val_injective
      unfold node gap at z;omega
  by_cases h:prev a=address G i j
  · rw [if_pos (eq.mp h),←h,prev_diagonal φ]
  · rw [if_neg (fun h'=>h (eq.mpr h')),offDiagonal _ _ _ h]

#print axioms right
#print axioms previous
end Paper7.PermissionUniversalMatrix
