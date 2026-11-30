import PhysicalGreedyTerminalWord

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

theorem final_request : Prints Frame.encode Frame.body := by
  have raw : Prints Frame.encode (fun f : Frame => pair f.fuel (pair f.stable f.accepted)) := copy _
  have st : Prints Frame.encode
    (fun f : Frame => pair f.zero (pair f.sentinel (pair f.limit (pair f.cnf f.basis)))) := raw.second.first
  exact st.second.second.second.first.both
    (st.second.second.second.second.both raw.second.second)

/-- Manuscript-faithful extra N(A) call on the committed matrix; no
unprinted output or free query. The reused body carries all accepted ranks. -/
theorem literal_final (D : Decider) (d : Fin D.k) (ans : Frame→Word) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ f : Frame, ∀ t W,
      FileCall.Returns D d (Fields.word f.body) (Fields.word (ans f)) t W →
      let P := C*(f.encode.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o
        (Fields.word f.encode) (Fields.word (ans f)) u (max P W) := by
  obtain ⟨A,a,C,e,prep⟩ := final_request.returns
  refine ⟨call A a D,slot a d,C,e,?_⟩
  intro f t W live
  obtain ⟨p,hp,before⟩ := prep f
  obtain ⟨u,hu,done_⟩ := FileCall.executed A a D d _ _ _ p t p W before live
  exact ⟨u,by omega,space_mono done_ (max_le_max_right _ hp)⟩

#print axioms literal_final
end ETHSharpOuter.PhysicalGreedy.Rounds
