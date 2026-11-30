import Paper7.WordMultiTapeFlattenedConfig

/-! The measured two-pass printer starts with exactly the one original
symbol file. Its finite control is independent of all file contents. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming

theorem raw_config (r u k : ℕ) (alpha : Alphabet (Option X) B) (xs : List X) :
    start r u k alpha xs=FlattenedInput.config (start r u k alpha []).register (focus k) alpha.put xs:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨?_,rfl,?_⟩
  · simp only [start,Sequential.leftState,raw]
  · funext i z h
    change media k alpha xs i z h=if i=focus k then alpha.put (disk xs z) h else false
    refine Fin.lastCases ?_ (fun j=>?_) i
    · have ne : Fin.last (k+1)≠focus k:=by intro eq;have:=congrArg Fin.val eq;change k+1=k at this;omega
      simp only [media,Fin.lastCases_last,if_neg ne]
    · refine Fin.lastCases ?_ (fun j=>?_) j
      · simp only [media,Fin.lastCases_castSucc,Fin.lastCases_last,focus,if_true]
      · have ne:j.castSucc.castSucc≠focus k:=by
          intro eq;have:=congrArg Fin.val eq
          change j.val=k at this
          have:=j.isLt
          omega
        simp only [media,Fin.lastCases_castSucc,if_neg ne]

#print axioms raw_config
end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
