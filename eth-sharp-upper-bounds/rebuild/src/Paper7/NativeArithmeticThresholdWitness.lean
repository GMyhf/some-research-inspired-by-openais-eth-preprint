import Paper7.NativeArithmeticWeightedCount

/-! A literal bijection between the verifier's actual input bits and
the original choices followed by fresh threshold choices. -/
namespace Paper7.NativeArithmeticFile.Threshold

def splitInputs (z : Fin (n+w)→Bool) : (Fin n→Bool)×(Fin w→Bool):=
  (fun i=>z (i.castAdd w),fun i=>z (i.rev.natAdd n))

def witnessEquiv (n w : ℕ) : ((Fin n→Bool)×(Fin w→Bool)) ≃ (Fin (n+w)→Bool) where
  toFun u:=inputs u.1 u.2
  invFun:=splitInputs
  left_inv u:=by
    apply Prod.ext
    · funext i
      simp [splitInputs,inputs]
    · funext i
      simp [splitInputs,inputs]
  right_inv z:=by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [splitInputs,inputs]
    · intro j
      simp [splitInputs,inputs]

#print axioms witnessEquiv
end Paper7.NativeArithmeticFile.Threshold
