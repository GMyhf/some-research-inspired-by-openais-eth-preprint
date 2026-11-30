import ClauseMeasuredHistory

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open SharpUpper.Canonical (serial)

abbrev retainedBody (cnf basis acc : Word) := pair cnf (pair basis acc)
abbrev candidatePort (candidate cnf basis acc : Word) := pair candidate (retainedBody cnf basis acc)
abbrev rankedPort (candidate limit cnf basis acc : Word) :=
  pair candidate (pair limit (retainedBody cnf basis acc))

def MeasuredHistory.candidateWord {k} (s : MeasuredHistory k) := mask (s.table.w+1) s.candidate
def MeasuredHistory.acceptedWord {k} (s : MeasuredHistory k) :=
  serial (s.accepted.map (mask (s.table.w+1)))
def MeasuredHistory.scoreQuery {k} (s : MeasuredHistory k) :=
  (s.table.plainQuery s.packet.history.frames).input

theorem actual_retained_score_sender (k : Nat) (basis : MeasuredHistory k → Word)
    (basisParameter : Prints basis (fun s=>tally s.B)) :
    Computes (fun s=>candidatePort s.candidateWord s.rawCNF (basis s) s.acceptedWord)
      (MeasuredHistory.scoreQuery (k:=k)) := by
  let src := fun s : MeasuredHistory k=>candidatePort s.candidateWord s.rawCNF (basis s) s.acceptedWord
  have r := copy src
  have p := r.second.second.first.then_ basisParameter
  have h : Prints src (MeasuredHistory.parameterInput (k:=k)) :=
    p.both (r.second.first.both (r.first.both r.second.second.second))
  exact h.computes.then_ (all_actual_history_query k)

theorem actual_ranked_score_sender (k : Nat) (basis limit : MeasuredHistory k → Word)
    (basisParameter : Prints basis (fun s=>tally s.B)) :
    Computes (fun s=>rankedPort s.candidateWord (limit s) s.rawCNF (basis s) s.acceptedWord)
      (MeasuredHistory.scoreQuery (k:=k)) := by
  let src := fun s : MeasuredHistory k=>rankedPort s.candidateWord (limit s) s.rawCNF (basis s) s.acceptedWord
  have r := copy src
  have p : Prints src (fun s=>candidatePort s.candidateWord s.rawCNF (basis s) s.acceptedWord) :=
    r.first.both r.second.second
  exact p.computes.then_ (actual_retained_score_sender k basis basisParameter)

theorem tagged_basis_parameter (k : Nat) (basis : MeasuredHistory k → Word) :
    Prints (fun s=>pair (tally s.B) (basis s)) (fun s=>tally s.B) :=
  (copy (fun s : MeasuredHistory k=>pair (tally s.B) (basis s))).first

/-- Keeps the solver and its exact reply explicit, including its charged
run. No semantic score is synthesized or formatted for free. -/
theorem attach_score_call {α : Type} {src qry : α → Word} (emit : Computes src qry)
    (D : Decider) (d : Fin D.k) (reply : α → Word) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word (qry s)) (Fields.word (reply s)) t W →
      let P := C*((src s).length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (src s)) (Fields.word (reply s)) u (max P W) := by
  obtain ⟨A,a,C,e,prep⟩ := emit
  refine ⟨call A a D,slot a d,C,e,?_⟩
  intro s t W done
  obtain ⟨p,hp,before⟩ := prep s
  obtain ⟨u,hu,res⟩ := FileCall.executed A a D d _ _ _ p t (C*((src s).length+1)^e) W before done
  exact ⟨u,by omega,res⟩

#print axioms actual_retained_score_sender
#print axioms actual_ranked_score_sender
#print axioms tagged_basis_parameter
#print axioms attach_score_call
end SharpETH.GeneralSender.ClauseBank
