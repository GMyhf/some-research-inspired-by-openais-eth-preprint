import Paper7.NativeFrequencyCall
import Paper7.NativeChoiceFrequency

/-! The physical flag counter is exactly the ordinary frequency of
canonical original codes, with no truncation or extra witnesses. -/
namespace Paper7.NativeChoiceFrequency
open NativeBinary PermissionExposedCompactRank

 theorem rank_count {M:ℕ} (m:ℤ→Bool) (s fields candidate:ℕ) (codes:Fin M→ℕ)
    (bound:∀i,codes i<2^(s+1)) (candidateBound:candidate<2^(s+1))
    (input:∀i:Fin M,view m (fields+(s+1)*i.val) (s+1)=
      (BitStream.low (s+1) (codes i) []).reverse):
    rank (fun j=>decide (view m (fields+(s+1)*j) (s+1)=
      (BitStream.low (s+1) candidate []).reverse)) M=count codes candidate:=by
  classical
  rw [rank,PermissionExposedCountShift.count_sum,count]
  apply Finset.sum_congr rfl
  intro i _
  rw [input i]
  simp only [NativeFieldChoice.padded_injective _ _ _ (bound i) candidateBound]
  by_cases eq:codes i=candidate <;> simp [eq]

#print axioms rank_count
end Paper7.NativeChoiceFrequency
