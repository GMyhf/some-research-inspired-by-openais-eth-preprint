import T2OuterDispatchGreedyWhole02
import T2OuterDispatchDenseCountABI

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy.Rounds
open SharpETH.Compact.NativeIncidenceEnvelope (Query)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH.Compact (lowBits)

/-- Preserve the exact individual W and t ceilings when substituting the
raw high-parity implementation for each actual score call and the final one. -/
theorem measured_rounds_from_raw {k : Nat} (D : Decider) (d : Fin D.k)
    (s : GreedyPlan k) (T W : Nat → Nat → Nat) (finishT finishW : Nat)
    (raw : ∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
      let a := activeAt s j i
      let q := withBasisScore a.request a.frames
      ∃ t ≤ T j i, FileCall.Returns D d (Fields.word q.input)
        (Fields.word (lowBits (q.n+1) (sourceCount q))) t (W j i))
    (finish : let q := withBasisFinal s.final s.final.selectedRows
      ∃ t ≤ finishT, FileCall.Returns D d (Fields.word q.input)
        (Fields.word (lowBits (q.n+1) (sourceCount q))) t finishW) :
    (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
      let a := activeAt s j i
      let q := withBasisScore a.request a.frames
      ∃ t ≤ T j i, FileCall.Returns D d (Fields.word q.input)
        (Fields.word (mask (s.table.n+1) (zeroCount q))) t (W j i)) ∧
    (let q := withBasisFinal s.final s.final.selectedRows
      ∃ t ≤ finishT, FileCall.Returns D d (Fields.word q.input)
        (Fields.word (mask (s.table.n+1) (zeroCount q))) t finishW) := by
  constructor
  · intro j i
    let a := activeAt s j i
    let q := withBasisScore a.request a.frames
    obtain ⟨t,ht,run⟩ := raw j i
    have yes := actual_dense_reply_transport D d q t (W j i) run
    exact ⟨t,ht,yes⟩
  · let q := withBasisFinal s.final s.final.selectedRows
    obtain ⟨t,ht,run⟩ := finish
    have yes := actual_dense_reply_transport D d q t finishW run
    exact ⟨t,ht,yes⟩

#print axioms measured_rounds_from_raw
end SharpETH.GeneralSender.ClauseBank