import T2ModeMachineVisitSweepCombined
import NativeModePadPackedCallback
import NativeModePhysicalFoldCount

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeSourceCount
open NativeBucket.Width.Menu (Base Slot)
open scoped BigOperators Classical

private def fibreJet (b : Base) (d K : Nat) (w : Word (Slot b) K) :
    Jet (d+1) (d+1) :=
  ∑ S ∈ (eligible K : Finset (Finset (Incidence b.q))).filter
    (fun T => codeOf (rectangularSlot b) K T = w), rectangularWeight b d S

private theorem packed_jet_scalar (u : DenotedMode) (d : Nat) :
    packedFibreScalar u d =
    coeffSum (d+1) (d+1) (fibreJet u.base d u.buffer.val.K (physicalMode u.buffer.val)) := by
  change (∑ j ∈ Finset.range (d+1), finiteReads (d+1) (d+1)
    (fibreJet u.base d u.buffer.val.K (physicalMode u.buffer.val)) j) = _
  rw [←Fin.sum_univ_eq_sum_range]
  unfold coeffSum
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteReads,dif_pos j.isLt]

/-- The real rectangular fold adds the exact native contribution at visited
legal words, and zero at rejected words. Since illegal fibres are empty,
both branches agree with the same mathematical sum, including K=0. -/
private theorem ordinal_scalar (b : PackedBranch) (j : Fin b.fold.N)
    (atMode : b.semantic j.val = packedFibreScalar (b.denote j.val) b.n) :
    b.fold.coeff j.val =
      coeffSum (b.n+1) (b.n+1)
        (fibreJet (b.denote 0).base b.n b.K (sweptModeEquiv b.J b.K j)) := by
  let u := b.denote j.val
  have hmask : physicalMode u.buffer.val = sweptModeEquiv b.J b.K j :=
    actual_swept_mode u.buffer.val j rfl
  change (if legal u.incidences u.buffer.val.K u.deg then b.semantic j.val else 0) = _
  by_cases h : legal u.incidences u.buffer.val.K u.deg
  · rw [if_pos h,atMode,packed_jet_scalar]
    change coeffSum (b.n+1) (b.n+1)
      (fibreJet (b.denote 0).base b.n b.K (physicalMode u.buffer.val)) = _
    rw [hmask]
  · rw [if_neg h]
    have bad : ¬legal (modeOf (rectangularSlot (b.denote 0).base) Finset.univ) b.K
        (readMode (sweptModeEquiv b.J b.K j)) := by
      rw [←hmask]
      exact fun h' => h ((denoted_mode_exact_guard u).mpr h')
    unfold fibreJet
    rw [no_illegal_fibre _ _ _ bad,Finset.sum_empty]
    exact (map_zero (coeffSumAdd (b.n+1) (b.n+1))).symm

/-- Exact integer readout for the actually reached complete sweep, not
only a residue. The semantics are required only for the visited ordinals.
The retained precision uses n even if the residual query has fewer variables. -/
theorem PackedBranch.sweep_readout (b : PackedBranch) (k : Nat)
    (retained : b.q.n ≤ b.n)
    (cutoff : b.K = k*(b.q.rows.length+2*b.n))
    (arity : ∀ i : Fin b.q.rows.length, ∀ t ∈ b.q.rows.get i, t.card ≤ k)
    (atMode : ∀ j : Fin b.fold.N, b.semantic j.val = packedFibreScalar (b.denote j.val) b.n) :
    (b.fold.acc b.fold.N).val = sourceCount b.q := by
  cases b with
  | mk q n J Jpos K semantic =>
    dsimp only at cutoff
    subst K
    let b : PackedBranch := ⟨q,n,J,Jpos,k*(q.rows.length+2*n),semantic⟩
    let base := (b.denote 0).base
    let jet := fibreJet base n b.K
    have count := actual_rectangle_exact_count base n k retained arity jet (fun _ => rfl)
    change (∑ j : Fin b.fold.N,
      coeffSum (n+1) (n+1) (jet (sweptModeEquiv J b.K j))).val = sourceCount q at count
    change (∑ j ∈ Finset.range b.fold.N, b.fold.coeff j).val = sourceCount q
    rw [←Fin.sum_univ_eq_sum_range (fun j => b.fold.coeff j)]
    exact (congrArg (fun x : Coeff (n+1) => x.val)
      (Finset.sum_congr rfl (fun j _ => ordinal_scalar b j (atMode j)))).trans count

#print axioms PackedBranch.sweep_readout
end SharpETH.Compact.ModeTraversal

