import T2ModeMachineBranchSeed
import T2ModeMachineVisitSweepCombined

set_option autoImplicit false
set_option warningAsError true
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact.T2ModeMachine (groups groups_pos)

private def emitted (k : Nat) (a : BranchInput) (pos : 0<a.n)
    (semantic : Nat → Coeff (a.n+1)) : PackedBranch :=
  ⟨a.q,a.n,groups a.n,groups_pos pos,a.K k,semantic⟩

private theorem emitted_seed (k : Nat) (a : BranchInput) (pos : 0<a.n)
    (semantic : Nat → Coeff (a.n+1)) :
    (branchMeasuredSeed k a).initial = (emitted k a pos semantic).fold.state 0 := by
  unfold ScheduleSeed.initial FoldInput.state FoldInput.acc
  rw [Finset.sum_range_zero]
  rfl

/-- Actual retained callback payload (every reached ordinal including
rejected ordinals) and charged seed state have size bounded by one
polynomial in the literal branch word. Callback definitions are the
ones produced from the measured J, K, and the exact residual q. -/
theorem reached_mode_payload_size (k : Nat) :
    ∃ C e : Nat, ∀ (a : BranchInput) (pos : 0<a.n) (semantic : Nat → Coeff (a.n+1)),
      let s := (emitted k a pos semantic).sweep
      let X := a.file.length+1
      let L := (s.fold.state 0).length
      L+2 ≤ C*X^e ∧
      ∀ (j : Nat) (h : j < s.fold.N),
        let z := (s.entrance j h).z
        z.env.length+1 ≤ C*X^e := by
  obtain ⟨A,i,seedSize⟩ := (actual_branch_seed k).size_bound
  obtain ⟨G,g,modeSize⟩ := actual_sweep_frame_sizes
  refine ⟨(A+2)+G*(A+2)^g,max i (i*g),?_⟩
  intro a pos semantic
  dsimp only
  let s := (emitted k a pos semantic).sweep
  let X := a.file.length+1
  let L := (s.fold.state 0).length
  let e := max i (i*g)
  let C := (A+2)+G*(A+2)^g
  have x1 : 1 ≤ X := by dsimp [X]; omega
  have bare : L ≤ A*X^i := by
    have z := seedSize a
    change (branchMeasuredSeed k a).initial.length ≤ _ at z
    rw [emitted_seed k a pos semantic] at z
    exact z
  have one : 1 ≤ X^i := Nat.one_le_pow _ _ x1
  have seed : L+2 ≤ (A+2)*X^i := by
    simpa only [Nat.add_mul] using Nat.add_le_add bare (Nat.mul_le_mul_left 2 one)
  have raised : G*(L+2)^g ≤ (G*(A+2)^g)*X^e := by
    calc
      _ ≤ G*((A+2)*X^i)^g := Nat.mul_le_mul_left G (Nat.pow_le_pow_left seed g)
      _ = (G*(A+2)^g)*X^(i*g) := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 (le_max_right i (i*g)))
  have first : L+2 ≤ C*X^e :=
    seed.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right x1 (le_max_left i (i*g))))
  refine ⟨first,?_⟩
  intro j hj
  have frm := (modeSize s j hj).2.1
  change (s.entrance j hj).z.dispatchInput.length ≤ G*(L+2)^g at frm
  have envLen :
      (s.entrance j hj).z.env.length+1 = (s.entrance j hj).z.dispatchInput.length := rfl
  rw [envLen]
  exact frm.trans (raised.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

#print axioms reached_mode_payload_size
end SharpETH.Compact.ModeTraversal

