import Paper7.NativeArithmeticHandoffPipeline

/-! At the outermost entry there are exactly two source files. Every
physical head is zero, and no unary-size word, matrix, counter origin
or populated work tape is included in the initial medium. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode CounterCode.Stmt.Emitter NativeBoolean

def packageLane (F : Family 3):=(sourceLayout F).slot (Fold.Replay.focus Transpose.wholeSize)
def originalLane (F : Family 3):=(adapterLayout F).slot 3

theorem distinct_inputs (F : Family 3) (j : Fin sourceSize) : (sourceLayout F).slot j≠originalLane F:=by
  intro same
  have hit:=(sourceLayout F).lookup_slot j
  rw [same,show (sourceLayout F).lookup (originalLane F)=none from Layout.raw_empty sourcePorts _] at hit
  contradiction

theorem ground_unmarked (F : Family 3) (xs : List Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9)
    (away : i≠originalLane F) : ground F xs false i z h=false:=by
  cases hit:(adapterLayout F).lookup i with
  | none=>simp [ground,hit]
  | some j=>
    have ne : j≠3:=by intro e;subst j;exact away ((adapterLayout F).slot_lookup i 3 hit).symm
    rw [←(adapterLayout F).slot_lookup i j hit,ground_top]
    fin_cases j <;> first | rfl | exact (ne rfl).elim

theorem blank_old (D : Description) (j : Fin sourceSize) (away:j≠Fold.Replay.focus Transpose.wholeSize) (z : ℤ) (h : Fin 7) :
    (Transpose.boot D.write).tape j z h=false:=by
  have whole (j : Fin sourceSize) : j≠Fold.Replay.focus Transpose.wholeSize→(Transpose.boot D.write).tape j z h=false:=by
    refine Fin.lastCases (fun _=>rfl) (fun i=>?_) j
    refine Fin.lastCases (fun bad=>(bad rfl).elim) (fun k _=>?_) i
    exact congrFun (Transpose.blank_work D.write k z) h
  exact whole j away

theorem raw_other (F : Family 3) (D : Description) (xs : List Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9)
    (noPackage : i≠packageLane F) (noBits : i≠originalLane F) : (original F D xs).tape i z h=false:=by
  cases hit:(sourceLayout F).lookup i with
  | none=>
    have clean:=source_unused F (Transpose.boot D.write) xs false i hit
    rw [original,clean.2];exact ground_unmarked F xs i z h noBits
  | some j=>
    have distinct : j≠Fold.Replay.focus Transpose.wholeSize:=by intro eq;subst j;exact noPackage ((sourceLayout F).slot_lookup i _ hit).symm
    by_cases lo:h.val<7
    · let a:Fin 7:=⟨h.val,lo⟩
      rw [original,←(sourceLayout F).slot_lookup i j hit,show h=low7.slot a from rfl,source_low]
      exact blank_old D j distinct z a
    · rw [original,source_high _ _ _ _ _ _ _ (by omega)]
      exact ground_unmarked F xs i z h noBits

theorem initial_media (F : Family 3) (D : Description) (xs : List Bool) :
    (start F D xs).head=(fun _=>0) ∧ ∀i z h,(start F D xs).tape i z h=
      if i=packageLane F then (if l:h.val<7 then digits (Streaming.sym .blank D.write z) ⟨h.val,l⟩ else false)
      else if i=originalLane F then bitTape xs z h else false:=by
  refine ⟨raw_zero F D xs,?_⟩;intro i z h
  change (original F D xs).tape _ _ _=_
  by_cases p:i=packageLane F
  · subst i;rw [if_pos rfl]
    by_cases lo:h.val<7
    · rw [dif_pos lo]
      let a:Fin 7:=⟨h.val,lo⟩
      change (sourceState F xs false (Transpose.boot D.write)).tape ((sourceLayout F).slot (Fold.Replay.focus Transpose.wholeSize)) z (low7.slot a)=_
      rw [source_low,Transpose.source_track]
    · rw [dif_neg lo,original,source_high _ _ _ _ _ _ _ (by omega)]
      exact ground_unmarked F xs _ z h (distinct_inputs F _)
  · rw [if_neg p];by_cases input:i=originalLane F
    · subst i;rw [if_pos rfl]
      have v:=source_unused F (Transpose.boot D.write) xs false (originalLane F) (Layout.raw_empty sourcePorts _)
      rw [original,v.2];exact (ground_top F xs false 3 z h).trans rfl
    · rw [if_neg input];exact raw_other F D xs i z h p input

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.initial_media
