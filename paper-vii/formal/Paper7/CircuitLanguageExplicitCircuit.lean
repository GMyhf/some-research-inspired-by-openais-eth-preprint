import Paper7.CircuitLanguageExplicitOutput
import Paper7.CircuitLanguageExplicitEvaluation
import Paper7.CircuitLanguageExplicitCoordinates

/-! A candidate's complete original shared DAG is evaluated with
protected earlier workspace. Only the single returning Boolean bit
is copied to its enclosing caller. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open ResidueVerdict

def circuit (s : Shape (Term k)) (b : Term k):Family k:=
  let l:=terms s
  let base:=next b
  let h:=ExplicitGate.start base s.g
  copyBack (.seq (process s.w s.g s.B base l.assignment l.table) (ExplicitGate.finish s.w s.g base l.assignment l.out s.B)) h b

theorem actual (s : Shape (Term k)) (N b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool)
    (cap : (terms s).assignment.eval v+s.w.eval v≤N.eval v) (room : N.eval v≤b.eval v):
    Works (N.eval v) (circuit s b) b v raw (answer (s.values v) raw):=by
  let l:=terms s
  let base:=next b
  let s':=s.values v
  let L:=layout s'
  let H:=ExplicitGate.start base s.g
  let body:=process s.w s.g s.B base l.assignment l.table
  let tail:=ExplicitGate.finish s.w s.g base l.assignment l.out s.B
  have A:l.assignment.eval v=L.assignment:=assignment_value s v
  have T:l.table.eval v=L.table:=table_value s v
  have O:l.out.eval v=L.out:=out_value s v
  have e:s.w.eval v=s'.w:=rfl
  have g:s.g.eval v=s'.g:=rfl
  have B:s.B.eval v=s'.B:=rfl
  have saved:base.eval v=b.eval v+1:=rfl
  have finish_:H.eval v=base.eval v+6*s'.g:=rfl
  have edge : L.table+s'.g*(6+2*s'.B)+s'.B=L.assignment:=(dimensions s').2.1
  have last_:L.out=L.table+s'.g*(6+2*s'.B):=rfl
  rw [A,e] at cap
  have pair_ : l.assignment.eval v+s.w.eval v≤base.eval v:=by omega
  have table_:l.table.eval v+s.g.eval v*(6+2*s.B.eval v)≤base.eval v:=by rw [T,g,B];omega
  have addr:l.out.eval v+s.B.eval v≤base.eval v:=by omega
  apply back
  intro m init
  let S:=trial s'.w s'.g s'.B (base.eval v) L.assignment L.table m s'.g
  let p:=ExplicitAddress.numeric m L.out s'.B
  have ran:=table_run s.w s.g s.B base l.assignment l.table v m m pair_ (by omega) table_ (fun _ _=>rfl)
  change agree (base.eval v+6*s.g.eval v) (rows 0 m (body.rows v)) _ at ran
  rw [A,T,e,g,B] at ran
  have physical:=ExplicitGate.finished s.w s.g base l.assignment l.out s.B v S pair_ addr (rows 0 m (body.rows v)) ran
  have protected_:=original_prefix s'.w s'.g s'.B (base.eval v) L.assignment L.table m s'.g
  have pointer : ExplicitAddress.numeric S L.out s'.B=p:=ExplicitStack.number_stable L.out s'.B (base.eval v) S m protected_ (by omega)
  have typed:=evaluated s' m (base.eval v) (show L.assignment+s'.w≤base.eval v from by omega)
  change ((decide (p<s'.w+s'.g) && ExplicitGate.namedBit S L.assignment (base.eval v) s'.w s'.g p) && ExplicitGate.current S (base.eval v) s'.g)=_ at typed
  simp only [A,O,e,g,B,pointer] at physical
  simp only [Family.rows,rows_append]
  refine ⟨physical.1.trans (typed.trans (answer_stable s' raw m (N.eval v) init cap)),?_⟩
  intro j hj
  have low:j<base.eval v:=by omega
  have upto:j<H.eval v:=by omega
  exact (physical.2 j upto).trans ((ran j (by omega)).trans (protected_ j low))

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.actual

