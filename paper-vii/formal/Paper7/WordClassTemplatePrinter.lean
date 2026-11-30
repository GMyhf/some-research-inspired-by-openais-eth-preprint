import Paper7.WordClassMutableExecution
import Paper7.WordClassPhysicalCommit
import Paper7.WordMultiTapeRowTemplate

/-! A fixed schema of mutable word instructions has an ordinary generator
which prints its authorized register references, LUT bits and output
markers. Nested row loops and branches are computed from the actual
public input lengths. -/
noncomputable section
namespace Paper7.WordClass.Physical.Templates
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation WordSimulation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem number (t:Term k) {α:Type} {s:α→W} {v:α→Fin k→ℕ} (param:∀i,Num s (fun a=>v a i)) :
    Num s (fun a=>t.eval (v a)) := by
  induction t with
  | var i=>exact param i
  | constant m=>exact constant s (tally m)
  | bin op l r L R=>
    cases op with
    | plus=>exact Capped.totalize (MainUniform.Numbers.plus L.computes R.computes)
    | minus=>exact Capped.totalize (MainUniform.Numbers.minus L.computes R.computes)
    | stride=>exact Capped.totalize (MainUniform.Numbers.mul L.computes R.successor.computes)

theorem extend_files {α:Type} {s:α→W} {v:α→Fin k→ℕ} (param:∀i,Num s (fun a=>v a i))
    {j:α→ℕ} (last:Num s j) (i:Fin (k+1)) : Num s (fun a=>extend (v a) (j a) i) := by
  refine Fin.lastCases ?_ (fun b=>?_) i
  · simpa only [extend,Fin.lastCases_last] using last
  · simpa only [extend,Fin.lastCases_castSucc] using param b

def encoded (rs:List Row):=FoldFiles.frames (rs.map Mutable.instruction)

theorem chunks (is:List I) (f:I→List Row):encoded (is.flatMap f)=is.flatMap (fun i=>encoded (f i)):=by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp only [List.flatMap_cons,encoded,List.map_append,frames_append] at *;rw [ih]

theorem emitted (F:Family k) {α:Type} {s:α→W} {v:α→Fin k→ℕ} (param:∀i,Num s (fun a=>v a i)):
    Prints s (fun a=>encoded (F.rows (v a))) := by
  induction F generalizing α with
  | empty=>exact constant _ []
  | gate l r dst op=>
    have t:=number l param
    have u:=number r param
    have d:=number dst param
    exact (t.both (u.both (d.both (constant s (opcodeTruth ⟨0,0,0,op⟩))))).both (constant s [])
  | seq a b A B=>
    apply ((A param).append (B param)).congr
    intro z;simp [encoded,Family.rows,frames_append]
  | each n F ih=>
    let size:=fun a=>n.eval (v a)
    let dom:=indexed s size
    have old:Prints dom (s∘Sigma.fst):=(copy dom).first
    have itr:Num dom (fun a=>a.2.val):=(copy dom).second
    have next (i:Fin (_+1)):=extend_files (v:=v∘Sigma.fst) (fun j=>old.then_ ((param j).reindex Sigma.fst)) itr i
    have batch:=ChoiceGrid.collect s size (fun a j=>encoded (F.rows (extend (v a) j.val))) (number n param) (ih next)
    apply batch.congr
    intro a
    simp only [Family.rows,chunks,←List.map_coe_finRange,List.flatMap_map];rfl
  | branch l r A B ha hb=>
    have eq:=Capped.totalize (MainUniform.Numbers.equals (number l param).computes (number r param).computes)
    apply (NativeDfsLeaf.MaskFile.choose eq (ha param) (hb param)).congr
    intro a;simp only [Family.rows,decide_eq_true_eq];split <;> rfl
  | local_ t F ih=>exact ih (extend_files param (number t param))

end Paper7.WordClass.Physical.Templates
#print axioms Paper7.WordClass.Physical.Templates.emitted
