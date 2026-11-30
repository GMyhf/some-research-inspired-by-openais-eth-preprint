import NativeBalancedBlock

namespace SharpETH.Compact.NativeBalancedBlock
open SharpETH.Compact.CanonicalDegrees.Cutoff (ceilRatio_index)

theorem ceil_cover (a : Block) : a.n ≤ a.J*a.b :=
  Nat.le_of_not_gt (fun h=>Nat.lt_irrefl _ ((ceilRatio_index a.pos).mpr h))

theorem ceil_pos (a : Block) (n : 0<a.n) : 0<a.b := by
  apply (ceilRatio_index a.pos).mpr
  simpa using n

def owner (a : Block) (i : Fin a.n) : Fin a.J :=
  ⟨i.val/a.b,(Nat.div_lt_iff_lt_mul (ceil_pos a (Nat.zero_lt_of_lt i.isLt))).mpr
    (i.isLt.trans_le (ceil_cover a))⟩

theorem block_owner (a : Block) (i : Fin a.n) :
    i∈a.set ↔ (owner a i).val=a.h := by
  have p := ceil_pos a (Nat.zero_lt_of_lt i.isLt)
  have low : a.lo ≤ i.val ↔ a.h*a.b ≤ i.val := by
    unfold Block.lo
    constructor
    · intro h
      cases Nat.le_total a.n (a.h*a.b) with
      | inl l =>
        rw [min_eq_left l] at h
        exact False.elim (Nat.not_le_of_gt i.isLt h)
      | inr l => simpa [min_eq_right l] using h
    · intro h
      exact (min_le_right _ _).trans h
  have upper : i.val<a.hi ↔ i.val<(a.h+1)*a.b := by
    unfold Block.hi
    constructor
    · intro h
      exact h.trans_le (min_le_right _ _)
    · intro h
      cases Nat.le_total a.n ((a.h+1)*a.b) with
      | inl l => simp [min_eq_left l, i.isLt]
      | inr l => simpa [min_eq_right l] using h
  simp only [Block.set,Finset.mem_filter,Finset.mem_univ,true_and,low,upper]
  rw [←Nat.le_div_iff_mul_le p,←Nat.div_lt_iff_lt_mul p]
  change (a.h ≤ i.val/a.b ∧ i.val/a.b<a.h+1) ↔ i.val/a.b=a.h
  omega

/-- The mathematical block family is a partition of the physical
ordered slots. Empty trailing blocks have no fictitious owner. -/
theorem exists_unique_group (n J : Nat) (p : 0<J) (i : Fin n) :
    ∃! h : Fin J,i∈(Block.mk n J h.val p).set := by
  let a : Block := ⟨n,J,0,p⟩
  let h := owner a i
  refine ⟨h,?_,?_⟩
  · change i∈(Block.mk n J h.val p).set
    exact (block_owner (Block.mk n J h.val p) i).mpr rfl
  · intro j e
    apply Fin.ext
    have eq := (block_owner (Block.mk n J j.val p) i).mp e
    exact eq.symm

#print axioms block_owner
#print axioms exists_unique_group
end SharpETH.Compact.NativeBalancedBlock

