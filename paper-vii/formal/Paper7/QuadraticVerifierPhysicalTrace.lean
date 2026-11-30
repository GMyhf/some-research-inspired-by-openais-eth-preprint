import Paper7.QuadraticVerifierPhysicalPhase

namespace Paper7.QuadraticVerifier.RankReduction.Physical

structure Shot where
  n : ℕ
  source : List (Poly n)
def Shot.e (h : Shot):=sortedRows h.source.length h.source
def Shot.tag (h : Shot) (i : ℕ):=tagBit h.e i
def Shot.finish (h : Shot):Tape.FinalRows:=if stateFlag false h.e then none else some (h.n,(h.e.filter curved).map Tape.encode)
def history : (n : ℕ)→List (Poly n)→List Shot
  | 0,qs=>[⟨0,qs⟩]
  | n+1,qs=>⟨n+1,qs⟩::history n (childRows (sortedRows qs.length qs) qs)
def firstFile : List Shot→Tape.FinalRows
  | []=>none
  | h::hs=>if stateFlag true h.e then firstFile hs else h.finish

theorem stage_query (qs : List (Poly n)):
    (Tape.inspectTape n (Tape.gaussTape n (qs.map Tape.encode)).lin).1=answer (sortedRows qs.length qs):=by
  have map_:=(Tape.gaussTape_exact qs).lin
  rw [map_,inspected,(final_echelon qs).2]

theorem chosen_flags_none (E : List (Poly n)) (eq:selected E=none):
    answer E=Tape.Decision.done ∧ stateFlag true E=false ∧ stateFlag false E=false:=by
  simp [selected_answer,eq,stateFlag]
theorem chosen_flags_stop (E : List (Poly n)) (i : Fin E.length) (eq:selected E=some i)
    (no:QuadraticVerifier.pivot (affinePart E[i.val])=none):
    answer E=Tape.Decision.stop ∧ stateFlag true E=false ∧ stateFlag false E=true:=by
  simp [selected_answer,eq,no,resultRow,stateFlag]
theorem chosen_flags_step (E : List (Poly n)) (i : Fin E.length) (p : Fin n) (eq:selected E=some i)
    (yes:QuadraticVerifier.pivot (affinePart E[i.val])=some p):
    answer E=Tape.Decision.solve (Tape.encode E[i.val]) p ∧ stateFlag true E=true ∧ stateFlag false E=false:=by
  simp [selected_answer,eq,yes,resultRow,stateFlag]

theorem finish_done (qs : List (Poly n)) (ok:stateFlag false (sortedRows qs.length qs)=false):
    (Shot.mk n qs).finish=some (n,(Tape.gaussTape n (qs.map Tape.encode)).quad):=by
  simp only [Shot.finish,Shot.e,ok,Bool.false_eq_true,if_false,(final_echelon qs).1,(Tape.gaussTape_exact qs).quad]
theorem finish_stop (qs : List (Poly n)) (ok:stateFlag false (sortedRows qs.length qs)=true):(Shot.mk n qs).finish=none:=by
  simp only [Shot.finish,Shot.e,ok,if_true]

theorem chosen_children (E qs : List (Poly (n+1))) (a : Fin E.length) (p : Fin (n+1)) (take:selected E=some a)
    (cut:QuadraticVerifier.pivot (affinePart E[a.val])=some p):childRows E qs=qs.map (replace (affinePart E[a.val]) p):=by
  simp [childRows,(chosen_iff E a p).mpr ⟨take,cut⟩]

theorem direct (n : ℕ) (qs : List (Poly n)):firstFile (history n qs)=(Tape.run n (qs.map Tape.encode)).1:=by
  induction n with
  | zero=>
    let E:=sortedRows qs.length qs
    have actual:=stage_query qs
    cases take:selected E with
    | none=>
      obtain ⟨tag,loop_,ok⟩:=chosen_flags_none E take
      have tr: (Tape.inspectTape 0 (Tape.gaussTape 0 (qs.map Tape.encode)).lin).1=Tape.Decision.done:=actual.trans tag
      simp only [history,firstFile,Shot.e,show stateFlag true (sortedRows qs.length qs)=false from loop_,Bool.false_eq_true,
        if_false,finish_done qs ok,Tape.run,Tape.runStage,tr]
    | some a=>
      cases cut:QuadraticVerifier.pivot (affinePart E[a.val]) with
      | some p=>exact p.elim0
      | none=>
        obtain ⟨tag,loop_,bad⟩:=chosen_flags_stop E a take cut
        have tr: (Tape.inspectTape 0 (Tape.gaussTape 0 (qs.map Tape.encode)).lin).1=Tape.Decision.stop:=actual.trans tag
        simp only [history,firstFile,Shot.e,show stateFlag true (sortedRows qs.length qs)=false from loop_,Bool.false_eq_true,
          if_false,finish_stop qs bad,Tape.run,Tape.runStage,tr]
  | succ n ih=>
    let E:=sortedRows qs.length qs
    have actual:=stage_query qs
    cases take:selected E with
    | none=>
      obtain ⟨tag,loop_,ok⟩:=chosen_flags_none E take
      have tr: (Tape.inspectTape (n+1) (Tape.gaussTape (n+1) (qs.map Tape.encode)).lin).1=Tape.Decision.done:=actual.trans tag
      simp only [history,firstFile,Shot.e,show stateFlag true (sortedRows qs.length qs)=false from loop_,Bool.false_eq_true,
        if_false,finish_done qs ok,Tape.run,Tape.runStage,tr]
    | some a=>
      cases cut:QuadraticVerifier.pivot (affinePart E[a.val]) with
      | none=>
        obtain ⟨tag,loop_,bad⟩:=chosen_flags_stop E a take cut
        have tr: (Tape.inspectTape (n+1) (Tape.gaussTape (n+1) (qs.map Tape.encode)).lin).1=Tape.Decision.stop:=actual.trans tag
        simp only [history,firstFile,Shot.e,show stateFlag true (sortedRows qs.length qs)=false from loop_,Bool.false_eq_true,
          if_false,finish_stop qs bad,Tape.run,Tape.runStage,tr]
      | some p=>
        obtain ⟨tag,loop_,_⟩:=chosen_flags_step E a p take cut
        have tr: (Tape.inspectTape (n+1) (Tape.gaussTape (n+1) (qs.map Tape.encode)).lin).1=Tape.Decision.solve (Tape.encode E[a.val]) p:=actual.trans tag
        let rs:=qs.map (replace (affinePart E[a.val]) p)
        have down:childRows E qs=rs:=chosen_children E qs a p take cut
        have eq: (Tape.substituteList (Tape.encode E[a.val]) p (qs.map Tape.encode)).1=rs.map Tape.encode:=(Tape.substituteList_exact ..).1
        simp only [history,firstFile,Shot.e,show stateFlag true (sortedRows qs.length qs)=true from loop_,if_true,Tape.run,Tape.runStage,tr,eq]
        exact down ▸ ih rs

theorem source_result (n : ℕ) (qs : List (Poly n)):firstFile (history n qs)=Tape.summary (reduce n qs):=
  (direct n qs).trans (Tape.run_exact n qs).1

theorem history_length (qs : List (Poly n)):(history n qs).length=n+1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [history,List.length_cons,ih]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.source_result

