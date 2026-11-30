import RankedBinaryGreedy

namespace SharpETH.GeneralSender
open ETHSharpOuter.BinaryGreedyRank

/-- Exact low-to-high radix for the outer enumeration. Repetitions are
preserved. The final digit bit is an inclusion flag, not the affine RHS. -/
theorem trial_slot (m p j : Nat) (hm : 0<(2*m)^p) (hj : j<(2*m)^p) (i : Fin p) :
    let d := (j/(2*m)^i.val)%(2*m)
    ((trialAt m p hm j i).1.val = d/2) ∧
      ((trialAt m p hm j i).2 = decide (d%2=1)) := by
  letI : NeZero ((2*m)^p) := ⟨hm.ne'⟩
  have val : Fin.ofNat ((2*m)^p) j = (⟨j,hj⟩ : Fin ((2*m)^p)) :=
    Fin.ext (Nat.mod_eq_of_lt hj)
  dsimp only [trialAt]
  rw [val]
  exact ⟨rfl,rfl⟩

#print axioms trial_slot
end SharpETH.GeneralSender
