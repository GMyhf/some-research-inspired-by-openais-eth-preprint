import FixedTrivialFlag
import FixedTrivialSemantics
import SharpFixedUniformDispatch

noncomputable section
namespace SharpETH.Fixed.CanonicalDispatch
open Paper7 NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Ordinary

theorem easy_valid (i : Input) (h : easyRows i.rows = true) :
    i.rows = [] ∨ i.rows.any (·.isEmpty) = true := by
  unfold easyRows at h
  rw [Bool.or_eq_true] at h
  exact h.imp List.isEmpty_iff.mp id

theorem easy_real :
    Computes (fun i : {i : Input // easyRows i.rows = true}=>src i.val)
      (fun i=>out i.val) := by
  apply (computes_trivial_count.reindex (fun i : {i : Input // easyRows i.rows = true} =>
    (i.val.n,i.val.rows))).congr
  intro i
  change SharpETH.Output.countWord (if i.val.rows.any (·.isEmpty) then 0 else 2^i.val.n) = _
  exact congrArg SharpETH.Output.countWord (Trivial.trivial_word_correct i.val.exactRows (easy_valid i.val i.property))

theorem selected_trivial (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a B b C c : ℕ,
      ∀ (i : Input) (t W : ℕ),
        (easyRows i.rows = false → FileCall.Returns D d (Fields.word (src i)) (Fields.word (out i)) t W) →
        let P := A*((src i).length+1)^a
        let Q := B*((src i).length+1)^b
        let U := C*((src i).length+1)^c
        ∃ u ≤ P+1+Q+(if easyRows i.rows = true then U else t),
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) u
            (max P (Q+(if easyRows i.rows = true then U else W))) := by
  obtain ⟨E,e,C,c,triv⟩ := easy_real
  let pos : Routines.Routine := ⟨D,d⟩
  let easy : Routines.Routine := ⟨E,e⟩
  obtain ⟨R,B,b,route⟩ := Routines.marked pos easy
  have tag : Computes src (fun i => easyRows i.rows :: src i) :=
    computes_trivial_tag.reindex (fun i : Input => (i.n,i.rows))
  obtain ⟨Z,o,A,a,pre⟩ := measured_forward tag R.device R.out
  refine ⟨Z,o,A,a,B,b,C,c,?_⟩
  intro i t W hp
  dsimp only
  cases flag : easyRows i.rows
  · have rr : (if easyRows i.rows then easy else pos).takes (src i) (out i) t W := by
      simpa only [flag,Bool.false_eq_true,if_false] using hp flag
    obtain ⟨q,hq,routed⟩ := route _ _ _ _ _ rr
    obtain ⟨u,hu,done⟩ := pre i (Fields.word (out i)) q _ routed
    simp only [Bool.false_eq_true,if_false]
    exact ⟨u,by omega,done⟩
  · obtain ⟨τ,hτ,run⟩ := triv ⟨i,flag⟩
    change τ ≤ C*((src i).length+1)^c at hτ
    have rr : (if easyRows i.rows then easy else pos).takes (src i) (out i) τ
          (C*((src i).length+1)^c) := by simpa only [flag,if_true] using run
    obtain ⟨q,hq,routed⟩ := route _ _ _ _ _ rr
    obtain ⟨u,hu,done⟩ := pre i (Fields.word (out i)) q _ routed
    simp only [if_true]
    exact ⟨u,by omega,done⟩

#print axioms easy_valid
#print axioms easy_real
#print axioms selected_trivial
end SharpETH.Fixed.CanonicalDispatch
